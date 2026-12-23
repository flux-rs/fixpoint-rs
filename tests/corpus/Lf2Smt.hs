{- | Rewrites a liquid-fixpoint Horn query, as flux writes it and as fq2horn writes LH's, in fixpoint-rs's syntax.

The query is read with LF's own parsers, item by item, so the items keep their order; or, from fq2horn, which has
LH's in memory, it is given as its items. The rewrites are the ones tests/horn/README.md lists. A form this module
doesn't know is an error, so no query is silently half-converted.
-}
module Lf2Smt (Item (..), isFunctionSort, itemsToSmt, lf2smt) where

import           Control.Exception              (evaluate, try)
import           Control.Monad                  (when)
import           Control.Monad.Trans.Class      (lift)
import           Control.Monad.Trans.State.Strict (StateT, put, runStateT)
import           Data.Char                      (isDigit, isHexDigit)
import           Data.Data                      (Data)
import           Data.Generics                  (extM, extQ, extT, gmapM, gmapQ, gmapT, listify)
import qualified Data.HashMap.Strict            as HM
import           Data.List                      (isPrefixOf, nub, stripPrefix)
import qualified Data.Map.Strict                as M
import           Data.Maybe                     (fromMaybe, isJust, mapMaybe)
import qualified Data.Set                       as S
import qualified Data.Text                      as T
import           Numeric                        (showFFloat)
import           Text.Megaparsec                (many, some, (<|>))
import qualified Text.Megaparsec                as MP
import           Text.Megaparsec.Char           (space1, string)
import qualified Text.Megaparsec.Char.Lexer     as L

import qualified Language.Fixpoint.Horn.Parse   as HP
import qualified Language.Fixpoint.Horn.Types   as H
import qualified Language.Fixpoint.Parse        as FP
import qualified Language.Fixpoint.Smt.Theories as Thy
import qualified Language.Fixpoint.SortCheck    as SC
import qualified Language.Fixpoint.Types        as F
import           Language.Fixpoint.Types.Config (SMTSolver (Z3))

-- | Converts the query `src`, LF's Horn syntax, to ours; with `infer`, the sort variables of its qualifiers are holes.
-- `Left` says why it can't.
lf2smt :: Bool -> FilePath -> String -> IO (Either String String)
lf2smt infer file src = do
  parsed <- try (evaluate (FP.doParse' (many itemP) file src))
  pure $ case parsed of
    Left err -> Left (show (err :: F.Error))
    Right items -> itemsToSmt infer items

--------------------------------------------------------------------------------------------------------------------
-- Reading
--------------------------------------------------------------------------------------------------------------------

-- | An item of LF's Horn syntax, as `hornP` reads it, but in the order of the query.
data Item
  = IQual F.Qualifier
  | IVar [F.Symbol] (H.Var H.Tag)  -- ^ A kvar, with the type variables its applications instantiate (fq2horn's)
  | ICstr (H.Cstr H.Tag)
  | IOpt String
  | ICon F.Symbol F.Sort
  | IDis F.Symbol F.Sort
  | IFun F.Equation
  | IData F.DataDecl
  | ICut F.KVar
  | IAxiom (F.Triggered F.Expr)
  deriving (Data)

-- | An item, as `hThingP` in LF's `Horn/Parse.hs` reads it; PLE's items and `numeric` aren't converted.
itemP :: FP.Parser Item
itemP = spaces *> parens body
  where
    body =  IQual <$> (reserved "qualif" *> HP.hQualifierP)
        <|> ICstr <$> (reserved "constraint" *> HP.hCstrP)
        <|> IVar [] <$> (reserved "var" *> HP.hVarP)
        <|> IOpt <$> (reserved "fixpoint" *> lexeme FP.stringR)
        <|> ICon <$> (reserved "constant" *> symbolP) <*> HP.sortP
        <|> IDis <$> (reserved "distinct" *> symbolP) <*> HP.sortP
        <|> IFun <$> (reserved "define_fun" *> defineP)
        <|> IData <$> (reserved "datatype" *> dataDeclP)
        <|> ICut <$> (reserved "cut" *> FP.kvarP)
        <|> IAxiom <$> (reserved "axiom" *> axiomP)
        <|> (oneOf ["define", "match", "numeric"] >>= \w -> fail ("unsupported: item `" ++ w ++ "`"))
    oneOf ws = foldr1 (<|>) [ w <$ reserved w | w <- ws ]

-- | Whitespace and comments, as LF's Horn parser takes them.
spaces :: FP.Parser ()
spaces = L.space space1 (L.skipLineComment ";") (L.skipBlockComment "/* " "*/")

lexeme :: FP.Parser a -> FP.Parser a
lexeme = FP.lexeme' spaces

reserved :: String -> FP.Parser ()
reserved = FP.reserved' spaces

sym :: String -> FP.Parser String
sym = lexeme . string

parens :: FP.Parser a -> FP.Parser a
parens p = sym "(" *> p <* sym ")"

symbolP :: FP.Parser F.Symbol
symbolP = lexeme FP.symbolR

bindsP :: FP.Parser [(F.Symbol, F.Sort)]
bindsP = parens (many (parens ((,) <$> symbolP <*> HP.sortP)))

defineP :: FP.Parser F.Equation
defineP = do
  name <- symbolP
  xts <- bindsP
  s <- HP.sortP
  body <- HP.exprP
  pure (F.mkEquation name xts body s)

dataDeclP :: FP.Parser F.DataDecl
dataDeclP = do
  (tc, n) <- parens ((,) <$> tyconP <*> (fromInteger <$> lexeme FP.naturalR))
  ctors <- parens (many ctorP)
  pure (F.DDecl tc n ctors)
  where
    ctorP = parens (F.DCtor <$> locSymbolP <*> parens (many fieldP))
    fieldP = parens (F.DField <$> locSymbolP <*> HP.sortP)
    locSymbolP = FP.locLexeme' spaces FP.symbolR
    tyconP = FP.mkFTycon =<< FP.locLexeme' spaces FP.upperIdR

axiomP :: FP.Parser (F.Triggered F.Expr)
axiomP = MP.try (parens (reserved "forall" *> (mkAxiom <$> bindsP <*> parens triggeredP)))
     <|> F.noTrigger <$> HP.exprP
  where
    triggeredP = sym "!" *> ((,) <$> HP.exprP <*> some patternP)
    patternP = sym ":pattern" *> parens (some HP.exprP)
    mkAxiom xts (e, ps) = F.TR (F.Patterns ps) (F.PAll xts e)

--------------------------------------------------------------------------------------------------------------------
-- Converting
--------------------------------------------------------------------------------------------------------------------

type Conv = Either String

unsupported :: String -> Conv a
unsupported = Left . ("unsupported: " ++)

-- | The query in our syntax. Without `--allowho`, LF drops the function-sorted parameters of kvars. LF's `distinct`
-- declares a constant, as `constant` does, which may declare it too, and makes it distinct from the other `distinct`
-- constants of its sort; here `declare-const` declares it, once, and our `distinct` items make them distinct, after
-- LF's last `distinct`. The sorts that LF takes as uninterpreted are declared first (`sortDecls`), each applied to one
-- number of arguments (`renameArities`). A qualifier the same as an earlier one but for its names is left out
-- (`uniqueQuals`). With `infer`, the sort variables of its qualifiers are holes.
itemsToSmt :: Bool -> [Item] -> Conv String
itemsToSmt infer items00 = do
  let items0 = numericSorts items00
      items1 = if allowHo items0 then items0 else dropFunctionParams items0
  (items2, unpacked) <- rewriteUeqs items1
  when (unpacked && mentions unpackSym items1) $
    unsupported ("`" ++ F.symbolString unpackSym ++ "`, which `~~` needs, is a name in the query")
  items3 <- renameArities ([ ICon unpackSym unpackSort | unpacked ] ++ items2)
  items <- uniqueQuals infer items3
  let constants = [ x | ICon x _ <- items ]
      lastDis = last (Nothing : [ Just i | (i, IDis _ _) <- zip [0 :: Int ..] items ])
  out <- concat <$> sequence
    [ (++ [ show_ g | Just i == lastDis, g <- distinctGroups items ]) <$> keptItem constants it
    | (i, it) <- zip [0 ..] items ]
  sorts <- sortDecls items
  pure (unlines (sorts ++ out))
  where
    keptItem constants (IDis x _) | x `elem` constants = pure []
    keptItem _ it = item infer it

-- | The items with the type variables that LH marks numeric as `Int`, and those it marks fractional as `Real`. LH marks
-- a type variable `a` of a `Num` class with a constant `a` of sort `num`, or `frac` for a `Fractional` one, which LF
-- looks up by name to let `a` unify with `int`, or `real`, as LH's specs need: `fromInteger :: x:Integer -> {v:a |
-- v = x}` equates an `a` with an integer. LF encodes `a` as `Int`, so its values are the integers: here they are
-- `Int`'s. The marking constants stay, as the kvars whose environments have them take them as arguments. A kvar's own
-- sort parameters stay too, in its declaration: each application instantiates them, at `Int` where it is at such a
-- type variable.
numericSorts :: [Item] -> [Item]
numericSorts items = [ numericIn (kept it) it | it <- items ]
  where
    marks = HM.fromList [ (x, t) | ICon x t <- items, t `elem` [F.FNum, F.FFrac] ]
    kept (IVar as _) = foldr HM.delete marks as
    kept _           = marks

-- | `a` with each sort `FObj x` that `marks` has as `num` as `Int`, and as `frac` as `Real`.
numericIn :: Data a => HM.HashMap F.Symbol F.Sort -> a -> a
numericIn marks = gmapT (numericIn marks) `extT` go
  where
    go (F.FObj x) | Just t <- HM.lookup x marks = if t == F.FFrac then F.FReal else F.FInt
    go t = gmapT (numericIn marks) t

-- | Whether the query has LF's option `--allowho`.
allowHo :: [Item] -> Bool
allowHo items = not (null [ () | IOpt "--allowho" <- items ])

-- | The `distinct` items of LF, as ours: the constants of each sort that isn't a function sort, if there are two or
-- more, in order. LF asserts the others distinct as nothing: no function, and a constant alone.
distinctGroups :: [Item] -> [SExpr]
distinctGroups items = [ List (Atom "distinct" : (sym' <$> xs)) | (_, xs) <- groups, length xs > 1 ]
  where
    dis = [ (show_ s, x) | IDis x t <- items, not (isFunctionSort t), Right s <- [sort Nothing t] ]
    groups = foldl add [] dis
    add gs (k, x) = case lookup k gs of
      Just _  -> [ (k', if k' == k then xs ++ [x] else xs) | (k', xs) <- gs ]
      Nothing -> gs ++ [(k, [x])]

item :: Bool -> Item -> Conv [String]
item infer it = case it of
  IQual q -> one <$> qualifier infer q
  IVar as k -> one <$> var as k
  ICstr c -> (\c' -> ["(constraint\n" ++ showCstr 1 c' ++ ")"]) <$> cstr c
  IOpt o -> option' o
  ICon x t -> one . decl x <$> sort Nothing t
  IDis x t -> one . decl x <$> sort Nothing t
  IFun e -> one <$> defineFun e
  IData d -> one <$> datatype d
  ICut k -> pure ["(cut $" ++ F.symbolString (F.kv k) ++ ")"]
  IAxiom a -> one <$> axiom a
  where
    one e = [show_ e]
    decl x t = List [Atom "declare-const", sym' x, t]

-- | LF's options that mean something here, and those that don't change what the query means. Higher-order values are
-- always allowed, and `--allowho` is read by `itemsToSmt` instead: without it, LF drops the function-sorted parameters
-- of kvars. LF's `horn` and `some` elimination are what we do by default. The others choose how LF solves: which kvars
-- it cuts, which binders it keeps, which solver it runs and for how long. And with `--no-string-theory`, LF's strings
-- are uninterpreted, where ours are SMT-LIB's: a query that holds with uninterpreted strings holds with SMT-LIB's.
option' :: String -> Conv [String]
option' o
  | Just ws <- lookup o options = pure [show_ (List (Atom <$> ("set-option" : ws)))]
  | o `elem` dropped || any (`isPrefixOf` o) ["--solver=", "--smtTimeout=", "--elimBound="] = pure []
  | otherwise = unsupported ("option " ++ o)
  where
    options = [ ("--scrape=both", [":scrape", "both"]), ("--scrape=head", [":scrape", "head"])
              , ("--allowhoqs", [":higher-order-qualifiers", "true"])
              , ("--eliminate=none", [":eliminate-non-cut", "false"]) ]
    dropped = [ "--allowho", "--eliminate=horn", "--eliminate=some", "--non-lin-cuts", "--auto-kuts"
              , "--no-env-reduction", "--noslice", "--explicit-kvars", "--no-string-theory" ]

-- | The items without each qualifier that is the same as an earlier one but for its name and the names of its
-- parameters: LH writes a qualifier again for each module that has it, under another name. Two qualifiers are the
-- same if they are once converted, without their names, and with each parameter renamed by its position, everywhere
-- its name occurs: the renaming is the same for both, and the positions are names no query has, so they are the same
-- qualifier only if they are up to the names of their parameters.
uniqueQuals :: Bool -> [Item] -> Conv [Item]
uniqueQuals infer items = go S.empty items
  where
    go _ [] = pure []
    go seen (it@(IQual q) : its) = do
      k <- key q
      if S.member k seen then go seen its else (it :) <$> go (S.insert k seen) its
    go seen (it : its) = (it :) <$> go seen its
    key q = do
      e <- qualifier infer q
      let positions = M.fromList (zip (atomText . F.qpSym <$> F.qParams q) ['%' : show i | i <- [0 :: Int ..]])
      pure $ case e of
        List (_ : _ : rest) -> show_ (List (renameAtoms positions <$> rest))
        _                   -> show_ e

-- | `e` with each atom that `names` has renamed: the name of a wildcard parameter, which ends in `#`, without it.
renameAtoms :: M.Map String String -> SExpr -> SExpr
renameAtoms names (List xs) = List (renameAtoms names <$> xs)
renameAtoms names (Atom a) = Atom (fromMaybe a (M.lookup a names <|> wildcard))
  where
    wildcard = case reverse a of
      '#' : r -> (++ "#") <$> M.lookup (reverse r) names
      _       -> Nothing

-- | LF's qualifier. Its sort variables `@(n)` are named by `par`, `T0`, `T1` and so on, or, with `infer`, are holes,
-- `?0`, `?1` and so on.
qualifier :: Bool -> F.Qualifier -> Conv SExpr
qualifier infer q = do
  let ts = F.qpSort <$> F.qParams q
      n = 1 + maximum (-1 : concatMap varsIn ts)
      names = [ (if infer then "?" else "T") ++ show i | i <- [0 .. n - 1] ]
  when (not infer && any (`elem` names) (concatMap sortNames ts)) $
    unsupported ("a sort named like a sort parameter of qualifier `" ++ F.symbolString (F.qName q) ++ "`")
  params <- mapM (qualParam (if n > 0 then Just names else Nothing)) (F.qParams q)
  body <- expr (F.qBody q)
  let params' = if n > 0 && not infer then List [Atom "par", List (Atom <$> names), List params] else List params
  pure (List [Atom "qualif", sym' (F.qName q), params', body])
  where
    qualParam names p = do
      t <- sort names (F.qpSort p)
      let mark = case F.qpPat p of
            F.PatLit -> "#"
            _        -> ""
      pure (List [Atom (atomText (F.qpSym p) ++ mark), t])

-- | A kvar's declaration. The type variables `as` that its sorts mention, uninterpreted sorts there, are its sort
-- parameters, named by `par`, which each application instantiates, as LF's substitutions of type variables,
-- `$k[@a:=int]`, instantiate them in the kvar's qualifier instances.
var :: [F.Symbol] -> H.Var H.Tag -> Conv SExpr
var as (H.HVar k ts n _) = do
  ts' <- mapM (sort Nothing) ts
  let self = if n == min 1 (length ts) then [] else [Atom ":self", Atom (show n)]
      params = [ Atom (F.symbolString a) | a <- as, any (mentionsObj a) ts ]
      sorts = if null params then List ts' else List [Atom "par", List params, List ts']
  pure (List ([Atom "var", Atom ('$' : F.symbolString k), sorts] ++ self))
  where
    mentionsObj a t = not (null (listify (== F.FObj a) t))

defineFun :: F.Equation -> Conv SExpr
defineFun e = do
  xts <- binders (F.eqArgs e)
  t <- sort Nothing (F.eqSort e)
  body <- expr (F.eqBody e)
  pure (List [Atom "define-fun", sym' (F.eqName e), xts, t, body])

-- | LF's datatype, with SMT-LIB's syntax: `(declare-datatype List (par (T) ((nil) (cons (head T) (tail (List
-- T))))))` for LF's `(datatype (List 1) ((nil ()) (cons ((head @(0)) (tail (List @(0)))))))`.
datatype :: F.DataDecl -> Conv SExpr
datatype (F.DDecl tc n ctors) = do
  let names = [ "T" ++ show i | i <- [0 .. n - 1] ]
  ctors' <- mapM (ctor names) ctors
  let body = if n > 0 then List [Atom "par", List (Atom <$> names), List ctors'] else List ctors'
  pure (List [Atom "declare-datatype", sym' (F.symbol tc), body])
  where
    ctor names (F.DCtor c fs) = List . (sym' (F.val c) :) <$> mapM (field names) fs
    field names (F.DField f t) = (\t' -> List [sym' (F.val f), t']) <$> sort (Just names) t

axiom :: F.Triggered F.Expr -> Conv SExpr
axiom (F.TR (F.Patterns ps) (F.PAll xts e)) | not (null ps) = do
  xts' <- binders xts
  e' <- expr e
  ps' <- mapM (fmap List . mapM expr) ps
  let triggered = List (Atom "!" : e' : concat [ [Atom ":pattern", p] | p <- ps' ])
  pure (List [Atom "axiom", List [Atom "forall", xts', triggered]])
axiom (F.TR _ e) = (\e' -> List [Atom "axiom", e']) <$> expr e

--------------------------------------------------------------------------------------------------------------------
-- Constraints
--------------------------------------------------------------------------------------------------------------------

-- | A constraint, as an s-expression whose `and`, `forall` and `=>` `showCstr` lays out.
cstr :: H.Cstr H.Tag -> Conv SExpr
cstr (H.CAnd cs) = List . (Atom "and" :) <$> mapM cstr cs
cstr (H.All (H.Bind x t p _) c) = do
  t' <- sort Nothing t
  body <- cstr c
  let fa = [Atom "forall", List [List [sym' x, t']]]
  if isTrue p
    then pure (List (fa ++ [body]))
    else (\p' -> List (fa ++ [List [Atom "=>", p', body]])) <$> pred' p
cstr (H.Head p (H.Tag s)) = (\p' -> List [Atom "tag", p', Atom (quote s)]) <$> pred' p
cstr (H.Head p H.NoTag) = pred' p

isTrue :: H.Pred -> Bool
isTrue (H.Reft F.PTrue) = True
isTrue _                = False

-- | A predicate of a binder or head: an expression in parentheses, a kvar's application, or a conjunction of them.
pred' :: H.Pred -> Conv SExpr
pred' (H.Reft e)   = (\e' -> List [e']) <$> expr e
pred' (H.Var k es) = List . (Atom ('$' : F.symbolString k) :) <$> mapM expr es
pred' (H.PAnd ps)  = List . (Atom "and" :) <$> mapM pred' ps

-- | Prints a constraint with one binder, hypothesis or conjunct per line.
showCstr :: Int -> SExpr -> String
showCstr depth c = case c of
  List [Atom "and"] -> pad ++ "(and)"
  List (Atom "and" : kids) -> pad ++ "(and\n" ++ joinLines (showCstr (depth + 1) <$> kids) ++ ")"
  List [Atom "forall", bs, body] -> pad ++ "(forall " ++ show_ bs ++ "\n" ++ showCstr (depth + 1) body ++ ")"
  List [Atom "=>", p, body] -> pad ++ "(=> " ++ show_ p ++ "\n" ++ showCstr (depth + 1) body ++ ")"
  _ -> pad ++ show_ c
  where
    pad = replicate (2 * depth) ' '
    joinLines = foldr1 (\a b -> a ++ "\n" ++ b)

-- | Whether LF's sort is a function sort as LF's `functionSort` has it: with sort parameters or arguments, so that a
-- polymorphic constant is one too.
isFunctionSort :: F.Sort -> Bool
isFunctionSort = isJust . F.functionSort

-- | The items without the parameters of kvars whose sort is a function sort, except self parameters, and without their
-- arguments in the kvars' applications, as LF's `sanitizeWfC` and `dropDeadSubsts` drop them without `--allowho`.
dropFunctionParams :: [Item] -> [Item]
dropFunctionParams items = dropIn <$> items
  where
    keep = HM.fromList [ (H.hvName k, kept' k) | IVar _ k <- items ]
    kept' k = [ i | (i, t) <- zip [0 ..] (H.hvArgs k), i < H.hvSelf k || not (isFunctionSort t) ]
    kept k xs = [ x | (i, x) <- zip [0 :: Int ..] xs, i `elem` HM.lookupDefault [0 ..] k keep ]
    dropIn (IVar as k) = IVar as k { H.hvArgs = kept (H.hvName k) (H.hvArgs k) }
    dropIn (ICstr c) = ICstr (dropCstr c)
    dropIn it = it
    dropCstr (H.CAnd cs) = H.CAnd (dropCstr <$> cs)
    dropCstr (H.All (H.Bind x t p m) c) = H.All (H.Bind x t (dropPred p) m) (dropCstr c)
    dropCstr (H.Head p m) = H.Head (dropPred p) m
    dropPred (H.Var k es) = H.Var k (kept k es)
    dropPred (H.PAnd ps) = H.PAnd (dropPred <$> ps)
    dropPred p = p

--------------------------------------------------------------------------------------------------------------------
-- Sort declarations
--------------------------------------------------------------------------------------------------------------------

-- | The declarations of the sorts that LF takes as uninterpreted, those that `sort` writes by a name that isn't built
-- in, a theory's or a datatype's: `(declare-ord-sort S n)` for one whose values a comparison, `<`, `<=`, `>` or `>=`,
-- takes, as LF's sort checking has it, and `(declare-sort S n)` for the others. A sort applied to different numbers
-- of arguments, which LF allows, can't be declared.
sortDecls :: [Item] -> Conv [String]
sortDecls items = mapM decl (nub (fst <$> ctors))
  where
    datatypes = [ F.symbolString (F.symbol tc) | IData (F.DDecl tc _ _) <- items ]
    builtin = ["Int", "Bool", "Real", "String", "int", "bool", "real"]
    ctors = nub [ c | c@(x, _) <- concatMap sortCtors (sortsIn items), x `notElem` builtin ++ datatypes ]
    ordered = nub (concatMap sortHead (comparedSorts items))
    decl x = case [ n | (y, n) <- ctors, y == x ] of
      [n] -> pure ("(" ++ keyword x ++ " " ++ x ++ " " ++ show n ++ ")")
      _   -> unsupported ("sort `" ++ x ++ "` applied to different numbers of arguments")
    keyword x = if x `elem` ordered then "declare-ord-sort" else "declare-sort"

-- | The items with each sort constructor that they apply to different numbers of arguments, which LF allows, as one
-- of its own for each number: `Pred` applied to two arguments as `Pred$2`. LF's sort checking never unifies two of
-- them, and its encoding makes them all `Int`. LH's abstract refinements, `Pred`, take any number of arguments, and LH
-- uses some sort constructors unapplied, as the arguments of others.
renameArities :: [Item] -> Conv [Item]
renameArities items = do
  let ctors = nub (concatMap sortCtors (sortsIn items))
      names = nub (fst <$> ctors) ++ [ F.symbolString (F.symbol tc) | IData (F.DDecl tc _ _) <- items ]
      over = nub [ x | (x, n) <- ctors, (y, m) <- ctors, x == y, n /= m ]
      clashes = [ x | x <- over, (y, n) <- ctors, x == y, arityName x n `elem` names ]
  mapM_ (\x -> unsupported ("sort `" ++ x ++ "` at several arities, whose names for them are taken")) (take 1 clashes)
  pure (renameIn over items)

-- | The name of the sort constructor `x` applied to `n` arguments, if `x` is applied to different numbers.
arityName :: String -> Int -> String
arityName x n = x ++ "$" ++ show n

-- | `a` with the sort constructors named in `over` named for their numbers of arguments.
renameIn :: Data a => [String] -> a -> a
renameIn over = gmapT (renameIn over) `extT` go
  where
    go t = case F.unFApp t of
      [F.FFunc a b] -> F.FFunc (go a) (go b)
      [F.FAbs i a] -> F.FAbs i (go a)
      h : args -> foldl F.FApp (renameHead (length args) h) (go <$> args)
      [] -> t
    renameHead n (F.FObj x) | F.symbolString x `elem` over = F.FObj (F.symbol (arityName (F.symbolString x) n))
    renameHead n (F.FTC c) | tyconText c `elem` over = F.FTC (tycon (arityName (tyconText c) n))
    renameHead _ h = h
    tycon = F.symbolFTycon . F.dummyLoc . F.symbol

-- | The sorts in `a`, outermost only.
sortsIn :: Data a => a -> [F.Sort]
sortsIn = (concat . gmapQ sortsIn) `extQ` (\t -> [t :: F.Sort])

-- | The sort constructors that `sort` writes by name in `t`, with the number of arguments of each application.
sortCtors :: F.Sort -> [(String, Int)]
sortCtors t
  | Just (_, args, ret) <- F.functionSort t = concatMap sortCtors (ret : args)
  | otherwise = case F.unFApp t of
      F.FTC c : _ | tyconName c == "BitVec" -> []
      h : args -> [ (x, length args) | x <- sortHead h ] ++ concatMap sortCtors args
      [] -> []

-- | The name of the sort constructor that `sort` writes at the head of `t`, unless it is a theory's. LF's `num` and
-- `Frac` are written by name too.
sortHead :: F.Sort -> [String]
sortHead t = case F.unFApp t of
  F.FObj x : _ -> [F.symbolString x]
  F.FNum : _ -> ["num"]
  F.FFrac : _ -> ["Frac"]
  F.FTC c : _ | tyconName c `notElem` ["Map_t", "Set_Set", "Str", "BitVec"] -> [tyconText c]
  _ -> []

-- | The sorts of the comparisons in the items, `<`, `<=`, `>` and `>=`, as LF's sort checking has them: each in the
-- environment of the query's constants, functions, datatypes and theories, and of the binders around it.
comparedSorts :: [Item] -> [F.Sort]
comparedSorts items = concatMap inItem items
  where
    globals = F.fromListSEnv ([ (x, t) | ICon x t <- items ] ++ [ (x, t) | IDis x t <- items ]
                           ++ [ (F.eqName e, F.mkFFunc 0 (map snd (F.eqArgs e) ++ [F.eqSort e])) | IFun e <- items ]
                           ++ [ (x, F.tsSort s) | (x, s) <- F.toListSEnv theory ])
    theory = Thy.theorySymbols Z3 <> Thy.theorySymbols [ d | IData d <- items ]
    inItem (IQual q) = compared (bindS globals [ (F.qpSym p, F.qpSort p) | p <- F.qParams q ]) (F.qBody q)
    inItem (IFun e) = compared (bindS globals (F.eqArgs e)) (F.eqBody e)
    inItem (IAxiom (F.TR _ e)) = compared globals e
    inItem (ICstr c) = comparedCstr globals c
    inItem _ = []

bindS :: F.SEnv F.Sort -> [(F.Symbol, F.Sort)] -> F.SEnv F.Sort
bindS = foldl (\env (x, t) -> F.insertSEnv x t env)

comparedCstr :: F.SEnv F.Sort -> H.Cstr H.Tag -> [F.Sort]
comparedCstr env (H.CAnd cs) = concatMap (comparedCstr env) cs
comparedCstr env (H.All (H.Bind x t p _) c) = comparedPred inner p ++ comparedCstr inner c
  where
    inner = F.insertSEnv x t env
comparedCstr env (H.Head p _) = comparedPred env p

comparedPred :: F.SEnv F.Sort -> H.Pred -> [F.Sort]
comparedPred env (H.Reft e)   = compared env e
comparedPred env (H.Var _ es) = concatMap (compared env) es
comparedPred env (H.PAnd ps)  = concatMap (comparedPred env) ps

-- | The sorts of the comparisons in `e`, in `env`: of the first operand whose sort LF finds.
compared :: F.SEnv F.Sort -> F.Expr -> [F.Sort]
compared env e = case e of
  F.PAll xts b -> compared (bindS env xts) b
  F.PExist xts b -> compared (bindS env xts) b
  F.ELam xt b -> compared (bindS env [xt]) b
  F.ELet x a b -> compared env a ++ compared (bindS env [ (x, s) | Just s <- [sortOf a] ]) b
  F.PAtom r a b | r `elem` [F.Lt, F.Le, F.Gt, F.Ge] ->
    take 1 (mapMaybe sortOf [a, b]) ++ compared env a ++ compared env b
  _ -> concatMap (compared env) (concat (gmapQ exprsIn e))
  where
    sortOf = SC.checkSortExpr F.dummySpan env

-- | The expressions in `a`, outermost only.
exprsIn :: Data a => a -> [F.Expr]
exprsIn = (concat . gmapQ exprsIn) `extQ` (\e -> [e :: F.Expr])

--------------------------------------------------------------------------------------------------------------------
-- LF's unsorted equality
--------------------------------------------------------------------------------------------------------------------

-- | The list of characters of a string, GHC's `unpackCString#`, declared in a query that needs it.
unpackSym :: F.Symbol
unpackSym = F.symbol "unpack"

unpackSort :: F.Sort
unpackSort = F.FFunc F.strSort (F.FApp (F.FTC F.listFTyCon) (F.FTC (F.symbolFTycon (F.dummyLoc (F.symbol "Char")))))

type Env = HM.HashMap F.Symbol F.Sort

-- | The items with LF's unsorted equalities `(~~ a b)` as equalities: `(= a b)` if `a` and `b` have one sort, or `(= a
-- (unpack b))` if `a` is a list of `Char` and `b` a string, as LF encodes both as strings; and whether any needs
-- `unpack`.
rewriteUeqs :: [Item] -> Conv ([Item], Bool)
rewriteUeqs items = runStateT (mapM rewrite items) False
  where
    env = HM.fromList ([ (x, t) | ICon x t <- items ] ++ [ (x, t) | IDis x t <- items ])
    rewrite (IQual q) = (\b -> IQual q { F.qBody = b }) <$> ueqs (bind env (qualParams q)) (F.qBody q)
    rewrite (IFun e) = (\b -> IFun e { F.eqBody = b }) <$> ueqs (bind env (F.eqArgs e)) (F.eqBody e)
    rewrite (IAxiom (F.TR t e)) = IAxiom . F.TR t <$> ueqs env e
    rewrite (ICstr c) = ICstr <$> ueqCstr env c
    rewrite it = pure it
    qualParams q = [ (F.qpSym p, F.qpSort p) | p <- F.qParams q ]

bind :: Env -> [(F.Symbol, F.Sort)] -> Env
bind env xts = HM.union (HM.fromList xts) env

ueqCstr :: Env -> H.Cstr H.Tag -> StateT Bool Conv (H.Cstr H.Tag)
ueqCstr env (H.CAnd cs) = H.CAnd <$> mapM (ueqCstr env) cs
ueqCstr env (H.All (H.Bind x t p m) c) = do
  let inner = bind env [(x, t)]
  p' <- ueqPred inner p
  H.All (H.Bind x t p' m) <$> ueqCstr inner c
ueqCstr env (H.Head p m) = (`H.Head` m) <$> ueqPred env p

ueqPred :: Env -> H.Pred -> StateT Bool Conv H.Pred
ueqPred env (H.Reft e) = H.Reft <$> ueqs env e
ueqPred env (H.Var k es) = H.Var k <$> mapM (ueqs env) es
ueqPred env (H.PAnd ps) = H.PAnd <$> mapM (ueqPred env) ps

-- | An expression with its unsorted equalities rewritten, in `env`.
ueqs :: Env -> F.Expr -> StateT Bool Conv F.Expr
ueqs env e = case e of
  F.PAll xts b -> F.PAll xts <$> ueqs (bind env xts) b
  F.PExist xts b -> F.PExist xts <$> ueqs (bind env xts) b
  F.ELam xt b -> F.ELam xt <$> ueqs (bind env [xt]) b
  F.PAtom F.Une _ _ -> lift (unsupported "`!~`")
  F.PAtom F.Ueq a b -> do
    a' <- ueqs env a
    b' <- ueqs env b
    ueq env a' b'
  _ -> gmapM (descend env) e

-- | Goes down to the expressions inside, but not into symbols, sorts or constants.
descend :: Data a => Env -> a -> StateT Bool Conv a
descend env = gmapM (descend env) `extM` ueqs env `extM` (pure :: F.Symbol -> StateT Bool Conv F.Symbol)
              `extM` (pure :: F.Sort -> StateT Bool Conv F.Sort)
              `extM` (pure :: F.Constant -> StateT Bool Conv F.Constant)
              `extM` (pure :: F.SymConst -> StateT Bool Conv F.SymConst)

-- | LF's `(~~ a b)` as an equality.
ueq :: Env -> F.Expr -> F.Expr -> StateT Bool Conv F.Expr
ueq env a b = case (ueqSideSort env a, ueqSideSort env b) of
  (Just sa, Just sb) | sa == sb -> pure (F.PAtom F.Eq a b)
  (Just sa, Just sb)
    | isCharList sa && sb == F.strSort -> unpacked (F.PAtom F.Eq a (unpackOf b))
    | sa == F.strSort && isCharList sb -> unpacked (F.PAtom F.Eq (unpackOf a) b)
  (sa, sb) -> lift (unsupported ("`~~` between `" ++ shown sa ++ "` and `" ++ shown sb ++ "`"))
  where
    unpacked x = put True >> pure x
    unpackOf = F.EApp (F.EVar unpackSym)
    shown = maybe "None" F.showpp

isCharList :: F.Sort -> Bool
isCharList t = case F.unFApp t of
  [F.FTC c, F.FTC ch] -> F.isListTC c && F.symbolString (F.symbol ch) == "Char"
  _                   -> False

-- | The sort of `e`, a side of `~~`, or `Nothing` if it isn't a name, a literal or an annotation.
ueqSideSort :: Env -> F.Expr -> Maybe F.Sort
ueqSideSort env e = case e of
  F.ESym _           -> Just F.strSort
  F.ECon (F.I _)     -> Just F.FInt
  F.EVar x           -> HM.lookup x env
  F.ECst _ t         -> Just t
  F.ECoerc _ t _     -> Just t
  _                  -> Nothing

-- | Whether the symbol `x` occurs in the items.
mentions :: F.Symbol -> [Item] -> Bool
mentions x = elem x . symbolsIn

symbolsIn :: Data a => a -> [F.Symbol]
symbolsIn = (concat . gmapQ symbolsIn) `extQ` (\s -> [s :: F.Symbol]) `extQ` (const [] :: F.Constant -> [F.Symbol])
            `extQ` (const [] :: F.SymConst -> [F.Symbol])

--------------------------------------------------------------------------------------------------------------------
-- Sorts and expressions
--------------------------------------------------------------------------------------------------------------------

-- | An s-expression of our syntax.
data SExpr = Atom String | List [SExpr]

show_ :: SExpr -> String
show_ (Atom a)  = a
show_ (List xs) = "(" ++ unwords (show_ <$> xs) ++ ")"

sym' :: F.Symbol -> SExpr
sym' = Atom . atomText

-- | A name as our syntax writes it: `_`, which is ours, as `_$`.
atomText :: F.Symbol -> String
atomText x = case F.symbolString x of
  "_" -> "_$"
  s   -> s

quote :: String -> String
quote s = "\"" ++ concatMap esc s ++ "\""
  where
    esc c = if c `elem` "\\\"" then ['\\', c] else [c]

-- | Names that LF has and that would mean something else here, or nothing.
lfOnly :: String -> Bool
lfOnly s = any (`isPrefixOf` s) ["Set_", "Map_"]
        || s `elem` ["Str", "BitVec", "lit", "app", "coerce", "lambda"]
        || maybe False allDigits (stripPrefix "Size" s)
        || bvToInt s || isJust (intToBv s)

allDigits :: String -> Bool
allDigits s = not (null s) && all isDigit s

-- | Whether `s` is `bvN_to_int`.
bvToInt :: String -> Bool
bvToInt s = case stripPrefix "bv" s of
  Just rest -> let (n, suffix) = span isDigit rest in not (null n) && suffix == "_to_int"
  Nothing   -> False

-- | `N` of `int_to_bvN`.
intToBv :: String -> Maybe String
intToBv s = case stripPrefix "int_to_bv" s of
  Just n | allDigits n -> Just n
  _                    -> Nothing

-- | A sort in our syntax; in a qualifier or datatype, with the names of its sort variables.
sort :: Maybe [String] -> F.Sort -> Conv SExpr
sort names t = case t of
  F.FInt -> pure (Atom "Int")
  F.FReal -> pure (Atom "Real")
  F.FNum -> pure (Atom "num")
  F.FFrac -> pure (Atom "Frac")
  F.FObj x -> named (F.symbolString x)
  F.FNatNum n -> pure (Atom (show n))
  F.FVar i -> case names of
    Just ns | i < length ns -> pure (Atom (ns !! i))
    Just _ -> unsupported ("a constructor's own sort variable, `@(" ++ show i ++ ")`")
    Nothing -> pure (Atom ("@(" ++ show i ++ ")"))
  _ | Just (vs, args, ret) <- F.functionSort t -> do
        args' <- mapM (sort names) args
        ret' <- sort names ret
        pure (List [Atom "func", Atom (show (length vs)), List args', ret'])
  _ -> case F.unFApp t of
    [F.FTC c] -> tycon c
    [F.FTC c, k, v] | tyconName c == "Map_t" ->
      (\k' v' -> List [Atom "Array", k', v']) <$> sort names k <*> sort names v
    [F.FTC c, a] | tyconName c == "Set_Set" -> (\a' -> List [Atom "Set", a']) <$> sort names a
    [F.FTC c, F.FTC w] | tyconName c == "BitVec", Just n <- stripPrefix "Size" (tyconName w), allDigits n ->
      pure (List [Atom "_", Atom "BitVec", Atom n])
    f : args@(_ : _) -> (\f' as -> List (f' : as)) <$> sort names f <*> mapM (sort names) args
    _ -> unsupported ("sort " ++ F.showpp t)
  where
    named s = if lfOnly s then unsupported ("sort `" ++ s ++ "`") else pure (Atom s)
    tycon c
      | tyconName c == "Str" = pure (Atom "String")
      | otherwise = named (tyconText c)

tyconName :: F.FTycon -> String
tyconName = F.symbolString . F.symbol

-- | The name of a sort constructor as `sort` writes it: LF's list as `list`.
tyconText :: F.FTycon -> String
tyconText c = if F.isListTC c then "list" else tyconName c

binders :: [(F.Symbol, F.Sort)] -> Conv SExpr
binders xts = List <$> mapM (\(x, t) -> (\t' -> List [sym' x, t']) <$> sort Nothing t) xts

-- | Theory functions with SMT-LIB's or cvc5's names.
renamed :: [(String, String)]
renamed =
  [ ("Set_sng", "set.singleton"), ("Set_cup", "set.union"), ("Set_cap", "set.inter"), ("Set_dif", "set.minus")
  , ("Set_mem", "set.member"), ("Set_sub", "set.subset"), ("Map_select", "select"), ("Map_store", "store")
  , ("strLen", "str.len"), ("strConcat", "str.++"), ("strPrefixOf", "str.prefixof"), ("strSuffixOf", "str.suffixof")
  , ("strContains", "str.contains"), ("strSubstr", "str.substr"), ("strIndexOf", "str.indexof") ]

-- | An expression in our syntax. An application is written uncurried, `(f a b)`; LF's `cast` is erased, as LF's
-- encoding erases it and each of LH's annotates a value of that sort.
expr :: F.Expr -> Conv SExpr
expr e = case e of
  F.ESym (F.SL s) -> pure (Atom (quote (T.unpack s)))
  F.ECon c -> constant c
  F.EVar x
    | lfOnly (F.symbolString x) -> unsupported ("`" ++ F.symbolString x ++ "`")
    | otherwise -> pure (sym' x)
  F.EApp _ _ -> app (F.splitEApp e)
  F.ENeg a -> list [pure (Atom "-"), expr a]
  F.EBin op a b -> list [pure (Atom (bop op)), expr a, expr b]
  F.ELet x a b -> list [pure (Atom "let"), (\a' -> List [List [sym' x, a']]) <$> expr a, expr b]
  F.EIte c a b -> list [pure (Atom "if"), expr c, expr a, expr b]
  F.ECst a _ -> expr a
  F.ELam (x, t) b -> list [pure (Atom "lam"), (\t' -> List [sym' x, t']) <$> sort Nothing t, expr b]
  F.PAnd [] -> pure (Atom "true")
  F.POr [] -> pure (Atom "false")
  F.PAnd es -> list (pure (Atom "and") : (expr <$> es))
  F.POr es -> list (pure (Atom "or") : (expr <$> es))
  F.PNot a -> list [pure (Atom "not"), expr a]
  F.PImp a b -> list [pure (Atom "=>"), expr a, expr b]
  F.PIff a b -> list [pure (Atom "<=>"), expr a, expr b]
  F.PAtom r a b -> (\r' -> list [pure (Atom r'), expr a, expr b]) =<< brel r
  F.PAll xts b -> list [pure (Atom "forall"), binders xts, expr b]
  F.PExist xts b -> list [pure (Atom "exists"), binders xts, expr b]
  F.ECoerc {} -> unsupported "`coerce`"
  _ -> unsupported ("expression " ++ F.showpp e)
  where
    list = fmap List . sequence

constant :: F.Constant -> Conv SExpr
constant (F.I n) = pure (Atom (show n))
constant (F.R d) = pure (Atom (showFFloat Nothing d ""))
constant (F.L t _)
  | '#' : b : digits <- T.unpack t, b `elem` "xb", not (null digits), all isHexDigit digits = pure (Atom (T.unpack t))
  | otherwise = unsupported "`lit`"

bop :: F.Bop -> String
bop F.Plus   = "+"
bop F.Minus  = "-"
bop F.Times  = "*"
bop F.Div    = "/"
bop F.Mod    = "mod"
bop F.RTimes = "*"
bop F.RDiv   = "/"

brel :: F.Brel -> Conv String
brel r = case r of
  F.Eq  -> pure "="
  F.Ne  -> pure "!="
  F.Gt  -> pure ">"
  F.Ge  -> pure ">="
  F.Lt  -> pure "<"
  F.Le  -> pure "<="
  F.Ueq -> unsupported "`~~`"
  F.Une -> unsupported "`!~`"

-- | An application, given as its head and arguments: LF's theory functions with ours.
app :: (F.Expr, [F.Expr]) -> Conv SExpr
app (f, args) = case (f, args) of
  (F.EVar x, _) | Just n <- intToBv (F.symbolString x) ->
    call (List [Atom "_", Atom "int_to_bv", Atom n])
  (F.EVar x, _) | bvToInt (F.symbolString x) -> call (Atom "ubv_to_int")
  (F.EVar x, [_]) | F.symbolString x == "Set_empty" -> pure (Atom "set.empty")
  (F.EVar x, [s]) | F.symbolString x == "Set_emp" -> (\s' -> List [Atom "=", s', Atom "set.empty"]) <$> expr s
  (F.EVar x, [ind, a]) | F.symbolString x == "app", Just raw <- indexed ind -> (\a' -> List [raw, a']) <$> expr a
  (F.EVar x, _) | Just new <- lookup (F.symbolString x) renamed -> call (Atom new)
  _ -> (\f' -> List . (f' :)) <$> expr f <*> mapM expr args
  where
    call h = List . (h :) <$> mapM expr args

-- | An indexed identifier, `(_ name i..)`, as it is written, as LF reads it, an application of `_`.
indexed :: F.Expr -> Maybe SExpr
indexed e = case F.splitEApp e of
  (F.EVar u, args@(_ : _)) | F.symbolString u == "_" -> List . (Atom "_" :) <$> mapM rawAtom args
  _ -> Nothing
  where
    rawAtom (F.EVar x) = Just (Atom (F.symbolString x))
    rawAtom (F.ECon (F.I n)) = Just (Atom (show n))
    rawAtom _ = Nothing

varsIn :: F.Sort -> [Int]
varsIn (F.FVar i)    = [i]
varsIn (F.FFunc a b) = varsIn a ++ varsIn b
varsIn (F.FAbs _ a)  = varsIn a
varsIn (F.FApp a b)  = varsIn a ++ varsIn b
varsIn _             = []

-- | The names of the sort constructors and uninterpreted sorts in a sort.
sortNames :: F.Sort -> [String]
sortNames (F.FObj x)    = [F.symbolString x]
sortNames (F.FTC c)     = [tyconName c]
sortNames (F.FFunc a b) = sortNames a ++ sortNames b
sortNames (F.FAbs _ a)  = sortNames a
sortNames (F.FApp a b)  = sortNames a ++ sortNames b
sortNames _             = []
