{- | Rewrites a liquid-fixpoint Horn query, as flux writes it and as fq2horn writes LH's, in fixpoint-rs's syntax.

The query is read with LF's own parsers, item by item, so the items keep their order; or, from fq2horn, which has
LH's in memory, it is given as its items. A form this module doesn't know is an error, so no query is silently
half-converted. The rewrites:

* Options. `(fixpoint "--flag")` items become `(set-option :name value)` or are dropped: `--scrape=X` is
  `:scrape X`, `--allowhoqs` is `:higher-order-qualifiers true`, `--eliminate=none` is `:eliminate-non-cut false`.
  `--eliminate=horn`, `--eliminate=some`, `--allowho` and the options that only choose how LF solves are dropped.
  Without `--allowho`, LF drops each kvar's function-sorted parameters but its self parameters, and their arguments
  in its applications; so does this module.
* Items. `constant`, `define_fun` and `datatype` are `declare-const`, `define-fun` and `declare-datatype`, with
  SMT-LIB's syntax for datatypes. A qualifier's sort parameters are holes, `((v ?0) (xs (List ?0)))`, inferred from
  its body, as LF drops the instances of a qualifier that don't sort. A qualifier equal to an earlier one up to
  renaming is left out.
* `distinct`. Each `(distinct x sort)` declares `x`; the `distinct` constants of each sort that isn't a function sort
  become one `(distinct x y..)` item, if there are two or more.
* Expressions. `(cast e sort)` is `e`. `(~~ a b)` is `(= a b)` if both sides have one sort, and `(= a (unpack b))` for
  a list of `Char` and a string; other uses of `~~` and `!~` are errors.
* Theories. Maps, sets, bags, strings and bitvectors use SMT-LIB's (and cvc5's, for sets and bags) names, uncurried:
  `(Array k v)`, `select`, `store`, `(Set a)`, `set.union`, `(Bag a)`, `bag.union_disjoint`, `String`, `str.len`,
  `(_ BitVec 32)`, `((_ int_to_bv 32) x)`, ... LF's `(Bag_empty n)` is the bag of no element, whose multiplicities
  are all `n` in LF's encoding on z3's arrays: `bag.empty` for `n` 0, and an error otherwise.
* Sorts. A sort LF doesn't know is declared with `declare-ord-sort`, as LF lets `<` compare the values of any sort. A
  sort applied to different numbers of arguments is one sort per number: `Pred$2` for `Pred` applied to two. LH's
  numeric marks on type variables (binders of sort `num` or `frac`) are dropped, and the variable is `Int` or `Real`
  (`numericSorts`).
* Names. LH's constants for a datatype's constructors, selectors and testers are left out. A variable named `_` is
  `_$`.
* Constraints. `(forall ((x Int) p) c)` is `(forall ((x Int)) (=> p c))`, or `(forall ((x Int)) c)` when `p` is
  `(true)`. A predicate's expressions are written bare, `(> x 0)`, without LF's parentheses around them, `((> x 0))`.
-}
module Lf2Smt (Item (..), isFunctionSort, itemsToSmt, lf2smt) where

import           Control.Exception              (evaluate, try)
import           Control.Monad                  (foldM, when)
import           Control.Monad.Trans.Class      (lift)
import           Control.Monad.Trans.State.Strict (StateT, put, runStateT)
import           Data.Char                      (isDigit, isHexDigit)
import           Data.Data                      (Data)
import           Data.Generics                  (extM, extQ, extT, gmapM, gmapQ, gmapT, listify)
import qualified Data.HashMap.Strict            as HM
import           Data.List                      (isPrefixOf, stripPrefix)
import qualified Data.Map.Strict                as M
import           Data.Maybe                     (fromMaybe, isJust)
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
import qualified Language.Fixpoint.Types        as F

-- | Converts the query `src`, LF's Horn syntax, to ours. `Left` says why it can't.
lf2smt :: FilePath -> String -> IO (Either String String)
lf2smt file src = do
  parsed <- try (evaluate (FP.doParse' (many itemP) file src))
  pure $ case parsed of
    Left err -> Left (show (err :: F.Error))
    Right items -> itemsToSmt False items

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

-- | The query in our syntax. LF's `distinct` declares a constant, as `constant` does, which may declare it too, and
-- makes it distinct from the other `distinct` constants of its sort; here `declare-const` declares it, once, and our
-- `distinct` items make them distinct, after LF's last `distinct`. The sorts that LF takes as uninterpreted are
-- declared first (`sortDecls`). A qualifier the same as an earlier one but for its names is left out (`uniqueQuals`).
-- With `infer`, the sort variables of its qualifiers are holes.
itemsToSmt :: Bool -> [Item] -> Conv String
itemsToSmt infer items0 = do
  items1 <- pruned (numericSorts items0)
  (items2, unpacked) <- rewriteUeqs items1
  when (unpacked && mentions unpackSym items1) $
    unsupported ("`" ++ F.symbolString unpackSym ++ "`, which `~~` needs, is a name in the query")
  (sorts, items3, kinds) <- sortDecls ([ ICon unpackSym unpackSort | unpacked ] ++ items2)
  items <- uniqueQuals infer items3
  let constants = S.fromList [ x | ICon x _ <- items ]
      lastDis = last (Nothing : [ Just i | (i, IDis _ _) <- zip [0 :: Int ..] items ])
  out <- concat <$> sequence
    [ (++ [ show_ g | Just i == lastDis, g <- distinctGroups kinds items ]) <$> keptItem kinds constants it
    | (i, it) <- zip [0 ..] items ]
  pure (unlines (sorts ++ out))
  where
    keptItem _ constants (IDis x _) | S.member x constants = pure []
    keptItem kinds _ it = item kinds infer it

-- | The items with the type variables that LH marks numeric as `Int`, and those it marks fractional as `Real`. LH marks
-- a type variable `a` of a `Num` class with a constant `a` of sort `num`, or `frac` for a `Fractional` one, which LF
-- looks up by name to let `a` unify with `int`, or `real`, as LH's specs need: `fromInteger :: x:Integer -> {v:a |
-- v = x}` equates an `a` with an integer. LF encodes `a` as `Int`, so its values are the integers: here they are
-- `Int`'s. The marking constants then mean nothing, and `pruned` drops them. A kvar's own sort parameters stay, in
-- its declaration: each application instantiates them, at `Int` where it is at such a type variable.
numericSorts :: [Item] -> [Item]
numericSorts items
  | HM.null marks = items
  | otherwise     = [ numericIn (kept it) it | it <- items ]
  where
    marks = HM.fromList [ (x, t) | ICon x t <- items, t `elem` [F.FNum, F.FFrac] ]
    kept (IVar as _) = foldr HM.delete marks as
    kept _           = marks

-- | `a` with each sort `FObj x` that `marks` has as `num` as `Int`, and as `frac` as `Real`.
numericIn :: Data a => HM.HashMap F.Symbol F.Sort -> a -> a
numericIn marks = gmapT (numericIn marks) `extT` go `extT` (id :: F.Symbol -> F.Symbol)
  where
    go (F.FObj x) | Just t <- HM.lookup x marks = if t == F.FFrac then F.FReal else F.FInt
    go t = gmapT (numericIn marks) t

-- | Whether the query has LF's option `--allowho`.
allowHo :: [Item] -> Bool
allowHo items = not (null [ () | IOpt "--allowho" <- items ])

-- | The `distinct` items of LF, as ours: the constants of each sort that isn't a function sort, if there are two or
-- more, in order, the sorts in the order they first come. LF asserts the others distinct as nothing: no function, and
-- a constant alone.
distinctGroups :: Kinds -> [Item] -> [SExpr]
distinctGroups kinds items = [ List (Atom "distinct" : (sym' <$> groups M.! k)) | k <- nubOrd (fst <$> dis)
                                                                       , length (groups M.! k) > 1 ]
  where
    dis = [ (show_ s, x) | IDis x t <- items, not (isFunctionSort t), Right s <- [sort kinds [] t] ]
    groups = M.fromListWith (flip (++)) [ (k, [x]) | (k, x) <- dis ]

-- | An item in our syntax, with the kinds that `sortDecls` infers.
item :: Kinds -> Bool -> Item -> Conv [String]
item kinds infer it = case it of
  IQual q -> one <$> qualifier infer q
  IVar as k -> one <$> var kinds as k
  ICstr c -> (\c' -> ["(constraint\n" ++ showCstr 1 c' ")"]) <$> cstr kinds c
  IOpt o -> option' o
  ICon x _ | theoryFun (F.symbolString x) -> pure []
  ICon x t -> one . decl x <$> sort kinds [] t
  IDis x t -> one . decl x <$> sort kinds [] t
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
  params <- mapM (qualParam (zip [0 ..] names)) (F.qParams q)
  body <- expr (F.qBody q)
  let params' = if n > 0 && not infer then List [Atom "par", List (Atom <$> names), List params] else List params
  pure (List [Atom "qualif", sym' (F.qName q), params', body])
  where
    qualParam names p = do
      t <- sort M.empty names (F.qpSort p)
      let mark = case F.qpPat p of
            F.PatLit -> "#"
            _        -> ""
      pure (List [Atom (atomText (F.qpSym p) ++ mark), t])

-- | A kvar's declaration. The type variables `as` that its sorts mention, uninterpreted sorts there, are its sort
-- parameters, named by `par`, which each application instantiates, as LF's substitutions of type variables,
-- `$k[@a:=int]`, instantiate them in the kvar's qualifier instances. One applied to sorts is a sort constructor, `(m
-- 1)`, as `kinds` has it.
var :: Kinds -> [F.Symbol] -> H.Var H.Tag -> Conv SExpr
var kinds as (H.HVar k ts n _) = do
  ts' <- mapM (sort kinds []) ts
  let self = if n == min 1 (length ts) then [] else [Atom ":self", Atom (show n)]
      params = [ sortParam (F.symbolString a) (arityOf kinds (KVarArity k a)) | a <- as, any (mentionsObj a) ts ]
      sorts = if null params then List ts' else List [Atom "par", List params, List ts']
  pure (List ([Atom "var", Atom ('$' : F.symbolString k), sorts] ++ self))
  where
    mentionsObj a t = not (null (listify (== F.FObj a) t))

defineFun :: F.Equation -> Conv SExpr
defineFun e = do
  xts <- binders (F.eqArgs e)
  t <- sort M.empty [] (F.eqSort e)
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
    field names (F.DField f t) = (\t' -> List [sym' (F.val f), t']) <$> sort M.empty (zip [0 ..] names) t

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
cstr :: Kinds -> H.Cstr H.Tag -> Conv SExpr
cstr kinds (H.CAnd cs) = List . (Atom "and" :) <$> mapM (cstr kinds) cs
cstr kinds (H.All (H.Bind x t p0 _) c) = do
  t' <- sort kinds [] t
  body <- cstr kinds c
  let fa = [Atom "forall", List [List [sym' x, t']]]
      p = if isPoly t then kvarsOf p0 else p0
  if isTrue p
    then pure (List (fa ++ [body]))
    else (\p' -> List (fa ++ [List [Atom "=>", p', body]])) <$> pred' p
cstr _ (H.Head p (H.Tag s)) = (\p' -> List [Atom "tag", p', Atom (quote s)]) <$> pred' p
cstr _ (H.Head p H.NoTag) = pred' p

isTrue :: H.Pred -> Bool
isTrue (H.Reft F.PTrue) = True
isTrue (H.PAnd ps)      = all isTrue ps
isTrue _                = False

-- | Whether `t` is a polymorphic sort. The refinement of a binder of such a sort, as `fail = \@a -> foo @a` gives
-- `fail` `{v | v = foo}`, holds at every instance: LH writes it without the instances, which nothing then fixes, and
-- our guards can't say "at every instance". So `cstr` keeps of it only its kvars, whose parameters may be
-- polymorphic, and drops the rest, which only assumes less.
isPoly :: F.Sort -> Bool
isPoly F.FAbs {} = True
isPoly _         = False

-- | The kvar applications of `p`, the rest made true.
kvarsOf :: H.Pred -> H.Pred
kvarsOf p = case p of
  H.Var {}  -> p
  H.PAnd ps -> H.PAnd (kvarsOf <$> ps)
  H.Reft _  -> H.Reft F.PTrue

-- | A predicate of a binder or head: an expression, a kvar's application, or a conjunction of them.
pred' :: H.Pred -> Conv SExpr
pred' (H.Reft e)   = expr e
pred' (H.Var k es) = List . (Atom ('$' : F.symbolString k) :) <$> mapM expr es
pred' (H.PAnd ps)  = List . (Atom "and" :) <$> mapM pred' ps

-- | Prints a constraint with one binder, hypothesis or conjunct per line, as a difference string, which a constraint's
-- depth, thousands of binders in LH's, doesn't make quadratic.
showCstr :: Int -> SExpr -> ShowS
showCstr depth c = case c of
  List [Atom "and"] -> pad . showString "(and)"
  List (Atom "and" : kids) ->
    pad . showString "(and\n" . joined (showCstr (depth + 1) <$> kids) . showChar ')'
  List [Atom "forall", bs, body] ->
    pad . showString "(forall " . shows_ bs . showChar '\n' . showCstr (depth + 1) body . showChar ')'
  List [Atom "=>", p, body] ->
    pad . showString "(=> " . shows_ p . showChar '\n' . showCstr (depth + 1) body . showChar ')'
  _ -> pad . shows_ c
  where
    pad = showString (replicate (2 * depth) ' ')
    joined = foldr1 (\a b -> a . showChar '\n' . b)

-- | Whether LF's sort is a function sort as LF's `functionSort` has it: with sort parameters or arguments, so that a
-- polymorphic constant is one too.
isFunctionSort :: F.Sort -> Bool
isFunctionSort = isJust . F.functionSort

-- | The items without what ours has no use for:
--
-- * the parameters of kvars whose sort is a function sort, except self parameters, and their arguments in the
--   kvars' applications, as LF's `sanitizeWfC` and `dropDeadSubsts` drop them without `--allowho`;
-- * LH's marks of numeric type variables, constants of sort `num` or `frac` (see `numericSorts`), and the binders and
--   kvar parameters of those sorts, which are the marks again, as LH makes every binder in scope a kvar's parameter:
--   nothing else mentions them, so no qualifier instance that takes one can be proved;
-- * the constants named like a datatype's constructor, selector or tester, which LH declares as constants too, and
--   which the datatype declares here.
pruned :: [Item] -> Conv [Item]
pruned items = mapM prune [ it | it <- items, keptItem it ]
  where
    ho = allowHo items
    dropped t = isMark t || (not ho && isFunctionSort t)
    masks = HM.fromList [ (H.hvName k, mask k) | IVar _ k <- items ]
    mask k = [ i < H.hvSelf k || not (dropped t) | (i, t) <- zip [0 ..] (H.hvArgs k) ]
    kept k xs = maybe xs (\m -> [ x | (True, x) <- zip m xs ]) (HM.lookup k masks)
    dataNames = S.fromList (concat [ ctorNames c | IData d <- items, c <- F.ddCtors d ])
    keptItem (ICon x t) = not (isMark t || S.member x dataNames)
    keptItem (IDis x t) = not (isMark t || S.member x dataNames)
    keptItem _ = True
    prune (IVar as k) = pure (IVar as k { H.hvArgs = kept (H.hvName k) (H.hvArgs k) })
    prune (ICstr c) = ICstr <$> pruneCstr c
    prune it = pure it
    pruneCstr (H.CAnd cs) = H.CAnd <$> mapM pruneCstr cs
    pruneCstr (H.All (H.Bind x t p m) c)
      | not (isMark t) = H.All (H.Bind x t (prunePred p) m) <$> pruneCstr c
      | isTrue p = pruneCstr c
      | otherwise = unsupported ("a fact about `" ++ F.symbolString x ++ "`, of sort " ++ F.showpp t)
    pruneCstr (H.Head p m) = pure (H.Head (prunePred p) m)
    prunePred (H.Var k es) = H.Var k (kept k es)
    prunePred (H.PAnd ps) = H.PAnd (prunePred <$> ps)
    prunePred p = p

-- | Whether LF's sort is that of LH's marks of numeric type variables.
isMark :: F.Sort -> Bool
isMark t = t == F.FNum || t == F.FFrac

-- | The names that a datatype's constructor declares: its own, its selectors' and its tester's, `is$C`.
ctorNames :: F.DataCtor -> [F.Symbol]
ctorNames (F.DCtor c fs) = F.val c : F.symbol ("is$" ++ F.symbolString (F.val c)) : (F.val . F.dfName <$> fs)

--------------------------------------------------------------------------------------------------------------------
-- Sort declarations
--------------------------------------------------------------------------------------------------------------------

-- | The declarations of the sorts that LF takes as uninterpreted, those that `sort` writes by a name that isn't built
-- in, a theory's or a datatype's, as `(declare-ord-sort S n)`, in the order they first come, the items, with the uses
-- that `splitUnder` splits renamed, and the arities of the sort constructors and sort variables, as `inferKinds`
-- infers them. LF's sort checking lets a comparison, `<`, `<=`, `>` or `>=`, take the values of any of them, as it
-- encodes them all as `Int`. A sort constructor whose parameter is one is declared with its parameters' arities, as
-- `(declare-ord-sort Monad (1))`. A kvar's sort parameters are its own, not declared ones.
sortDecls :: [Item] -> Conv ([String], [Item], Kinds)
sortDecls items0 = do
  let datatypes = M.fromList [ (F.symbolString (F.symbol tc), n) | IData (F.DDecl tc n _) <- items0 ]
      names = S.fromList (fst <$> concatMap itemUses items0) <> M.keysSet datatypes
  least <- inferKinds False datatypes items0
  let taken = filter (`S.member` names) (concatMap (underNames datatypes least) items0)
  mapM_ (\x -> unsupported ("sort `" ++ x ++ "`, the name of a sort that `splitUnder` splits, is taken")) (take 1 taken)
  let items = splitUnder datatypes least items0
      declared = [ x | x <- nubOrd (fst <$> concatMap itemUses items)
                     , not (S.member x builtinSorts), not (M.member x datatypes) ]
  kinds <- inferKinds True datatypes items
  pure ([ declText kinds x | x <- declared ], filter (fitsKinds datatypes kinds) items, kinds)
  where
    itemUses (IVar as k) = [ u | u@(x, _) <- concatMap sortCtors (H.hvArgs k), x `notElem` (F.symbolString <$> as) ]
    itemUses it = concatMap sortCtors (sortsIn it)

-- | The declaration of the sort constructor `x`, with the arities of its parameters if one is a sort constructor.
declText :: Kinds -> String -> String
declText kinds x = "(declare-ord-sort " ++ x ++ " " ++ params ++ ")"
  where
    n = arityOf kinds (Arity x)
    ks = [ arityOf kinds (ParamArity x i) | i <- [0 .. n - 1] ]
    params = if all (== 0) ks then show n else "(" ++ unwords (show <$> ks) ++ ")"

-- | The names of the built-in sorts that `sort` writes by name.
builtinSorts :: S.Set String
builtinSorts = S.fromList ["Int", "Bool", "Real", "String", "int", "bool", "real"]

--------------------------------------------------------------------------------------------------------------------
-- Splitting under-applied uses
--------------------------------------------------------------------------------------------------------------------

-- | Where a head of a sort is: where a sort is expected, so that its number of arguments is its arity, or as the
-- argument of a parameter of a declared sort constructor, whose arity the parameter's gives.
data Position = SortPos | ParamPos
  deriving (Eq)

-- | What the heads of the sorts of an item are: the datatypes, with their arities, and the kvar's sort parameters, if
-- the item is a kvar's declaration. The other names are declared sort constructors.
data Heads = Heads (M.Map String Int) (S.Set F.Symbol)

-- | The heads and the sorts of an item.
itemHeads :: M.Map String Int -> Item -> (Heads, [F.Sort])
itemHeads datatypes (IVar as k) = (Heads datatypes (S.fromList as), H.hvArgs k)
itemHeads datatypes it          = (Heads datatypes S.empty, sortsIn it)

-- | The name of a declared sort constructor that `h` is.
declaredName :: Heads -> F.Sort -> Maybe String
declaredName hs@(Heads datatypes _) h = case namedHead hs h of
  Just x | not (M.member x datatypes) -> Just x
  _ -> Nothing

-- | The name of a declared sort constructor or a datatype that `h` is.
namedHead :: Heads -> F.Sort -> Maybe String
namedHead (Heads _ local) h = case h of
  F.FObj x | S.member x local -> Nothing
  _ -> case sortHead h of
    [x] | not (S.member x builtinSorts) -> Just x
    _ -> Nothing

-- | The arity of a declared sort constructor or a datatype `x`, as `kinds` has it.
namedArity :: M.Map String Int -> Kinds -> String -> Int
namedArity datatypes kinds x = M.findWithDefault (arityOf kinds (Arity x)) x datatypes

-- | The heads of the applications in `t` that `key` names, with their numbers of arguments and positions, `t` being at
-- `pos`.
headUses :: Heads -> (F.Sort -> Maybe String) -> Position -> F.Sort -> [(String, Int, Position)]
headUses hs key pos t
  | Just (_, args, ret) <- F.functionSort t = concatMap (headUses hs key SortPos) (ret : args)
  | otherwise = case F.unFApp t of
      [F.FTC c, F.FTC _] | tyconName c == "BitVec" -> []
      h : args -> [ (x, length args, pos) | Just x <- [key h] ] ++ concatMap (headUses hs key (argPos hs h)) args
      [] -> []

-- | The position of the arguments of the head `h`.
argPos :: Heads -> F.Sort -> Position
argPos hs h = if isJust (declaredName hs h) then ParamPos else SortPos

-- | The heads that `key` names in `t`, where a sort is expected and applied to fewer sorts than `arity` gives, with
-- their numbers of arguments.
underUses :: Heads -> (F.Sort -> Maybe String) -> (String -> Int) -> F.Sort -> [(String, Int)]
underUses hs key arity t = [ (x, n) | (x, n, SortPos) <- headUses hs key SortPos t, n < arity x ]

-- | The names that `splitUnder` gives the uses of the declared sort constructors and datatypes of the item.
underNames :: M.Map String Int -> Kinds -> Item -> [String]
underNames datatypes kinds it =
  let (hs, ts) = itemHeads datatypes it
   in [ arityName x n | t <- ts, (x, n) <- underUses hs (namedHead hs) (namedArity datatypes kinds) t ]

-- | The items with each use of a sort constructor or variable where a sort is expected, applied to fewer sorts than
-- its arity, as `kinds` has it, as a sort of its own for that number: a declared sort constructor or a datatype `x`
-- applied to `n` sorts as `x$n`, a polymorphic sort's variable as one that the sort binds too, and a kvar's sort
-- parameter `a` as `a$n`, which the kvar has too. LH's sorts apply them so: it refines every node of a type, the head
-- `m` of a type application `m a` included, giving the refinement the sort `m` alone, or `FUN Many r r a` for the
-- head `(->) a`, and it gives abstract refinements the sort `Pred` applied to the sorts of their arguments, as many
-- as they take. LF checks no arities, and encodes every such sort as `Int`, unrelated to the sort of `m a`, and so
-- are they here.
splitUnder :: M.Map String Int -> Kinds -> [Item] -> [Item]
splitUnder datatypes kinds = fmap item'
  where
    item' (IVar as k) =
      let hs = Heads datatypes (S.fromList as)
          ts = renameUses hs (namedHead hs) named . splitVars hs kinds <$> H.hvArgs k
          (as', ts') = splitParams hs kinds (H.hvName k) as ts
       in IVar as' k { H.hvArgs = ts' }
    -- The variables first, as `kinds` has their arities by the sorts as they are.
    item' it =
      let hs = Heads datatypes S.empty in rewriteSorts (renameUses hs (namedHead hs) named . splitVars hs kinds) it
    named x n h
      | n >= namedArity datatypes kinds x = h
      | F.FTC _ <- h = F.FTC (F.symbolFTycon (F.dummyLoc (F.symbol (arityName x n))))
      | otherwise    = F.FObj (F.symbol (arityName x n))

-- | `t` with each head that `key` names as `x`, where a sort is expected and applied to `n` sorts, as `renamed x n h`.
renameUses :: Heads -> (F.Sort -> Maybe String) -> (String -> Int -> F.Sort -> F.Sort) -> F.Sort -> F.Sort
renameUses hs key renamed = go SortPos
  where
    go pos t = case t of
      F.FFunc a b -> F.FFunc (go SortPos a) (go SortPos b)
      F.FAbs i b  -> F.FAbs i (go SortPos b)
      _ -> case F.unFApp t of
        [F.FTC c, F.FTC _] | tyconName c == "BitVec" -> t
        h : args -> foldl F.FApp (rename pos h (length args)) (go (argPos hs h) <$> args)
        [] -> t
    rename SortPos h n | Just x <- key h = renamed x n h
    rename _ h _ = h

-- | A polymorphic sort with its variables split as `splitUnder` says: the uses of a variable applied to fewer sorts
-- than its arity, as `kinds` has it, are a variable of their own for each number, which the sort binds too.
splitVars :: Heads -> Kinds -> F.Sort -> F.Sort
splitVars hs kinds t = case F.functionSort t of
  Just (vs@(_ : _), _, _) | not (null fresh) -> foldr F.FAbs (renameUses hs key renamed t) (snd <$> fresh)
    where
      key (F.FVar v) | v `elem` vs = Just (show v)
      key _ = Nothing
      arity x = arityOf kinds (VarArity t (read x))
      fresh = zip (nubOrd (underUses hs key arity t)) [1 + maximum (vs ++ varsIn t) ..]
      renamed x n h = maybe h F.FVar (lookup (x, n) fresh)
  _ -> t

-- | A kvar `k`'s sort parameters `as` and sorts `ts`, with its parameters split as `splitUnder` says: the uses of a
-- parameter `a` applied to fewer sorts than its arity, as `kinds` has it, are a parameter of their own for each
-- number `n`, `a$n`.
splitParams :: Heads -> Kinds -> F.Symbol -> [F.Symbol] -> [F.Sort] -> ([F.Symbol], [F.Sort])
splitParams hs kinds k as ts = (as ++ [ F.symbol (arityName x n) | (x, n) <- fresh ], renameUses hs key renamed <$> ts)
  where
    key (F.FObj a) | a `elem` as = Just (F.symbolString a)
    key _ = Nothing
    arity x = arityOf kinds (KVarArity k (F.symbol x))
    fresh = nubOrd (concatMap (underUses hs key arity) ts)
    renamed x n h = if (x, n) `elem` fresh then F.FObj (F.symbol (arityName x n)) else h

-- | The name of the sort constructor `x` applied to `n` arguments, if `splitUnder` splits it.
arityName :: String -> Int -> String
arityName x n = x ++ "$" ++ show n

-- | `a` with `f` applied to each of its sorts, outermost only, not going into symbols.
rewriteSorts :: Data a => (F.Sort -> F.Sort) -> a -> a
rewriteSorts f = gmapT (rewriteSorts f) `extT` f `extT` (id :: F.Symbol -> F.Symbol)

-- | The sorts in `a`, outermost only, not going into symbols.
sortsIn :: Data a => a -> [F.Sort]
sortsIn = (concat . gmapQ sortsIn) `extQ` (\t -> [t :: F.Sort]) `extQ` (const [] :: F.Symbol -> [F.Sort])

-- | The distinct elements of a list, in the order they first come.
nubOrd :: Ord a => [a] -> [a]
nubOrd = go S.empty
  where
    go _ [] = []
    go seen (x : xs)
      | S.member x seen = go seen xs
      | otherwise       = x : go (S.insert x seen) xs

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
  F.FTC c : _ | tyconName c `notElem` ["Map_t", "Set_Set", "Bag_t", "Str", "BitVec"] -> [tyconText c]
  _ -> []

--------------------------------------------------------------------------------------------------------------------
-- Kinds
--------------------------------------------------------------------------------------------------------------------

-- | What has an arity, the number of sorts it takes, 0 for a sort: LH writes no kinds, and `inferKinds` infers them.
data KindKey
  = Arity String               -- ^ a declared sort constructor
  | ParamArity String Int      -- ^ a parameter of a declared sort constructor
  | VarArity F.Sort Int        -- ^ a sort variable, of the polymorphic sort that binds it
  | KVarArity F.Symbol F.Symbol  -- ^ a sort parameter of a kvar
  deriving (Eq, Ord)

-- | The arities that `inferKinds` infers.
type Kinds = M.Map KindKey Int

arityOf :: Kinds -> KindKey -> Int
arityOf kinds k = M.findWithDefault 0 k kinds

-- | The side of an equation of arities whose arity is that of a head: a key's, a known one, of the head named, or
-- none, of a qualifier's pattern variable (see `fitsKinds`).
data KindLhs = Key KindKey | Fixed String Int | Free
  deriving (Eq, Ord)

-- | An arity: a known one, or a key's plus a number.
data Arity = Known Int | Plus KindKey Int
  deriving (Eq, Ord)

data KindEqn = KindEqn KindLhs Arity
  deriving (Eq, Ord)

plus :: Arity -> Int -> Arity
plus (Known k) n  = Known (k + n)
plus (Plus x k) n = Plus x (k + n)

-- | Where the sorts of an item are: a kvar's, with its sort parameters, a qualifier's, whose free sort variables are
-- pattern variables, or another's.
data KindScope = Global | InKVar F.Symbol [F.Symbol] | InQual
  deriving (Eq, Ord)

-- | The arities of the sort constructors and sort variables of the items, from their uses, as GHC's types use them,
-- which LH's are: a constructor or variable applied to `n` sorts where a sort is expected takes `n`, and one applied
-- to `n` sorts as the argument of a parameter that takes `k` sorts takes `n + k`, as `Monad (ST s)` applies `ST`,
-- which takes two, to one. A declared constructor's parameter takes what its arguments do; a datatype's, a theory's
-- and a sort variable's parameters are sorts. An arity nothing fixes is 0. Unless `exact`, a constructor or variable
-- applied to `n` sorts where a sort is expected takes at least `n`, and it takes the least that its uses allow (see
-- `splitUnder`); if `exact`, one of two arities, as Monad3's `m` in `m` and `m b`, is unsupported.
inferKinds :: Bool -> M.Map String Int -> [Item] -> Conv Kinds
inferKinds exact datatypes items = solveKinds exact (nubOrd (concatMap eqns sorts))
  where
    sorts = nubOrd ([ (scopeOf it, t) | it <- items, notVar it, t <- sortsIn it ]
                    ++ [ (InKVar (H.hvName k) as, t) | IVar as k <- items, t <- H.hvArgs k ])
    eqns (scope, t) = kindEqns datatypes scope [] (Known 0) t
    notVar IVar {} = False
    notVar _       = True
    scopeOf IQual {} = InQual
    scopeOf _        = Global

-- | The equations of the arities in `t`, expected to take `e` sorts, where `vars` are the keys of the sort variables
-- that polymorphic sorts around it bind.
kindEqns :: M.Map String Int -> KindScope -> [(Int, KindKey)] -> Arity -> F.Sort -> [KindEqn]
kindEqns datatypes scope vars e t
  | Just (vs, args, ret) <- F.functionSort t =
      let vars' = [ (v, VarArity t v) | v <- vs ] ++ vars
       in KindEqn (Fixed (F.showpp t) 0) e : concatMap (kindEqns datatypes scope vars' (Known 0)) (ret : args)
  | otherwise = case F.unFApp t of
      [F.FTC c, F.FTC _] | tyconName c == "BitVec" -> [KindEqn (Fixed "BitVec" 0) e]
      h : args ->
        let (lhs, params) = headKind datatypes scope vars h
         in KindEqn lhs (plus e (length args)) : concat (zipWith (kindEqns datatypes scope vars) params args)
      [] -> []

-- | The arity of a head of a sort, and what its parameters take.
headKind :: M.Map String Int -> KindScope -> [(Int, KindKey)] -> F.Sort -> (KindLhs, [Arity])
headKind datatypes scope vars h = case h of
  F.FVar i -> (maybe (if scope == InQual then Free else Fixed (F.showpp h) 0) Key (lookup i vars), sorts)
  F.FObj x | InKVar k as <- scope, x `elem` as -> (Key (KVarArity k x), sorts)
  _ -> case sortHead h of
    [x] | Just n <- M.lookup x datatypes -> (Fixed x n, sorts)
        | S.member x builtinSorts        -> (Fixed x 0, sorts)
        | otherwise                      -> (Key (Arity x), [ Plus (ParamArity x i) 0 | i <- [0 ..] ])
    _ -> (Fixed (F.showpp h) (theoryArity h), sorts)
  where
    sorts = repeat (Known 0)

theoryArity :: F.Sort -> Int
theoryArity (F.FTC c)
  | tyconName c == "Map_t"   = 2
  | tyconName c == "Set_Set" = 1
  | tyconName c == "Bag_t"   = 1
theoryArity _ = 0

-- | Whether the item, if it is a qualifier, has its pattern variables only where a sort is expected, as the kinds
-- have them: a qualifier's parameters are sorts here, not sort constructors. LH's qualifiers that it makes of a
-- datatype's constructors have them as the constructor's parameters, as `(IdentityT ?1 ?0)`, at any kind. They are
-- hints that LF tries, as the others, and those that `fitsKinds` drops aren't tried.
fitsKinds :: M.Map String Int -> Kinds -> Item -> Bool
fitsKinds datatypes kinds (IQual q) = all (go [] 0) (sortsIn q)
  where
    go bound e t
      | Just (vs, args, ret) <- F.functionSort t = all (go (vs ++ bound) 0) (ret : args)
      | otherwise = case F.unFApp t of
          [F.FTC c, F.FTC _] | tyconName c == "BitVec" -> True
          F.FVar i : args | i `notElem` bound -> e == 0 && null args
          h : args -> and (zipWith (go bound) (argArities h) args)
          [] -> True
    argArities h = case sortHead h of
      [x] | not (M.member x datatypes), not (S.member x builtinSorts) -> [ arityOf kinds (ParamArity x i) | i <- [0 ..] ]
      _ -> repeat 0
fitsKinds _ _ _ = True

-- | The arities that the equations give, each that nothing fixes the least that the others allow, 0 if it can be.
-- A head applied to `n` sorts where a sort is expected takes `n` if `exact`, and at least `n` otherwise.
solveKinds :: Bool -> [KindEqn] -> Conv Kinds
solveKinds exact eqns = do
  fixed <- concat <$> mapM (fixedArity exact) eqns
  known <- foldM (assign links) M.empty (if exact then bounds ++ fixed else fixed)
  kinds <- foldM (leastArity links lower) known (M.keys links ++ M.keys lower)
  mapM_ (checkBound kinds) (M.toList lower)
  pure kinds
  where
    links = M.fromListWith (++) (concat [ [(x, [(y, negate m)]), (y, [(x, m)])]
                                        | KindEqn (Key x) (Plus y m) <- eqns ])
    bounds = [ (x, n) | KindEqn (Key x) (Known n) <- eqns ]
    lower = M.fromListWith max bounds

-- | The arity that an equation fixes, if it fixes one, but for a key's applied where a sort is expected.
fixedArity :: Bool -> KindEqn -> Conv [(KindKey, Int)]
fixedArity exact (KindEqn (Fixed x n) (Known m))
  | n == m || (not exact && m < n) = pure []
  | otherwise = unsupported ("sort `" ++ x ++ "`, which takes " ++ show n ++ " sorts, where " ++ show m ++ " are")
fixedArity _ (KindEqn (Fixed x n) (Plus y m))
  | n >= m    = pure [(y, n - m)]
  | otherwise = unsupported ("sort `" ++ x ++ "` applied to more sorts than it takes")
fixedArity _ (KindEqn (Key _) _) = pure []
fixedArity _ (KindEqn Free _) = pure []

-- | `known` with `x` of arity `n`, and the arities that `links` relate to it.
assign :: M.Map KindKey [(KindKey, Int)] -> Kinds -> (KindKey, Int) -> Conv Kinds
assign links known (x, n)
  | n < 0 = unsupported (kindKeyText x ++ " of a negative arity")
  | otherwise = case M.lookup x known of
      Just m | m == n    -> pure known
             | otherwise -> unsupported (kindKeyText x ++ " of two arities, " ++ show m ++ " and " ++ show n)
      Nothing -> foldM (assign links) (M.insert x n known) [ (y, n + d) | (y, d) <- M.findWithDefault [] x links ]

-- | `known` with `x`'s arity, if nothing fixes it, as the least that `links` and the least arities `lower` allow.
leastArity :: M.Map KindKey [(KindKey, Int)] -> M.Map KindKey Int -> Kinds -> KindKey -> Conv Kinds
leastArity links lower known x
  | M.member x known = pure known
  | otherwise        = assign links known (x, maximum (M.mapWithKey least (offsets links x)))
  where
    least y d = M.findWithDefault 0 y lower - d

-- | Fails if `x` takes fewer than `n` sorts.
checkBound :: Kinds -> (KindKey, Int) -> Conv ()
checkBound kinds (x, n) = when (arityOf kinds x < n) $
  unsupported (kindKeyText x ++ ", which takes " ++ show (arityOf kinds x) ++ " sorts, applied to " ++ show n)

-- | The arities of the keys that `links` relate to `x`, given `x`'s as 0.
offsets :: M.Map KindKey [(KindKey, Int)] -> KindKey -> M.Map KindKey Int
offsets links x = go (M.singleton x 0) [(x, 0)]
  where
    go seen [] = seen
    go seen ((y, n) : rest) =
      let next = [ (z, n + d) | (z, d) <- M.findWithDefault [] y links, M.notMember z seen ]
       in go (foldr (uncurry M.insert) seen next) (next ++ rest)

kindKeyText :: KindKey -> String
kindKeyText (Arity x)        = "sort `" ++ x ++ "`"
kindKeyText (ParamArity x i) = "parameter " ++ show i ++ " of sort `" ++ x ++ "`"
kindKeyText (VarArity t i)   = "sort variable " ++ show i ++ " of `" ++ F.showpp t ++ "`"
kindKeyText (KVarArity k a)  = "sort parameter `" ++ F.symbolString a ++ "` of kvar `" ++ F.symbolString k ++ "`"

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
show_ e = shows_ e ""

shows_ :: SExpr -> ShowS
shows_ (Atom a)        = showString a
shows_ (List [])       = showString "()"
shows_ (List (x : xs)) = showChar '(' . shows_ x . foldr (\y r -> showChar ' ' . shows_ y . r) (showChar ')') xs

sym' :: F.Symbol -> SExpr
sym' = Atom . atomText

-- | A name as our syntax writes it: one of our keywords with `$` after it, as LH names a qualifier's parameter `or`
-- or `as`, and `_` as `_$`.
atomText :: F.Symbol -> String
atomText x
  | S.member s keywords = s ++ "$"
  | otherwise           = s
  where
    s = F.symbolString x

-- | The keywords of our syntax, which no name may be: `KEYWORDS` in `crates/fixpoint-lang/src/symbol.rs`.
keywords :: S.Set String
keywords = S.fromList
  [ "true", "false", "if", "let", "_", "as", "not", "and", "or", "forall", "exists", "lam", "mod", "func"
  , "+", "-", "*", "/", "=", "!=", "<", "<=", ">", ">=", "=>", "<=>", "!"
  , "Int", "Bool", "Real", "String", "BitVec", "Array", "Set", "Bag", "int", "bool", "real"
  , "qualif", "constraint", "var", "declare-const", "distinct", "define-fun", "declare-datatype", "declare-sort"
  , "declare-ord-sort", "par", "cut", "axiom", "set-option", "tag" ]

quote :: String -> String
quote s = "\"" ++ concatMap esc s ++ "\""
  where
    esc c = if c `elem` "\\\"" then ['\\', c] else [c]

-- | Names that LF has and that would mean something else here, or nothing.
lfOnly :: String -> Bool
lfOnly s = any (`isPrefixOf` s) ["Set_", "Map_", "Bag_"]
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

-- | A sort in our syntax, with `env` the names of the sort variables that binders around it bind: a qualifier's or a
-- datatype's, or a polymorphic sort's. A polymorphic sort names its own with `par`, among the names `paramNames` that
-- neither `env` nor the sort uses, each one a sort constructor, `(M n)`, if `kinds` has its arity above 0.
sort :: Kinds -> [(Int, String)] -> F.Sort -> Conv SExpr
sort kinds env t = case t of
  F.FInt -> pure (Atom "Int")
  F.FReal -> pure (Atom "Real")
  F.FNum -> pure (Atom "num")
  F.FFrac -> pure (Atom "Frac")
  F.FObj x -> named (F.symbolString x)
  F.FNatNum n -> pure (Atom (show n))
  F.FVar i -> case lookup i env of
    Just x -> pure (Atom x)
    Nothing -> unsupported ("the sort variable " ++ show i ++ ", which nothing binds")
  _ | Just (vs, args, ret) <- F.functionSort t -> do
        let used = (snd <$> env) ++ sortNames t
            own = zip vs (filter (`notElem` used) paramNames)
            env' = own ++ env
        args' <- mapM (sort kinds env') args
        ret' <- sort kinds env' ret
        let body = if null args then ret' else List [Atom "func", List args', ret']
            params = [ sortParam x (arityOf kinds (VarArity t v)) | (v, x) <- own ]
        pure (if null vs then body else List [Atom "par", List params, body])
  _ -> case F.unFApp t of
    [F.FTC c] -> tycon c
    [F.FTC c, k, v] | tyconName c == "Map_t" ->
      (\k' v' -> List [Atom "Array", k', v']) <$> sort kinds env k <*> sort kinds env v
    [F.FTC c, a] | tyconName c == "Set_Set" -> (\a' -> List [Atom "Set", a']) <$> sort kinds env a
    [F.FTC c, a] | tyconName c == "Bag_t" -> (\a' -> List [Atom "Bag", a']) <$> sort kinds env a
    [F.FTC c, F.FTC w] | tyconName c == "BitVec", Just n <- stripPrefix "Size" (tyconName w), allDigits n ->
      pure (List [Atom "_", Atom "BitVec", Atom n])
    f : args@(_ : _) -> (\f' as -> List (f' : as)) <$> sort kinds env f <*> mapM (sort kinds env) args
    _ -> unsupported ("sort " ++ F.showpp t)
  where
    named s = if lfOnly s then unsupported ("sort `" ++ s ++ "`") else pure (Atom s)
    tycon c = case tyconName c of
      "Str"  -> pure (Atom "String")
      "int"  -> pure (Atom "Int")
      "bool" -> pure (Atom "Bool")
      "real" -> pure (Atom "Real")
      _      -> named (tyconText c)

-- | A sort parameter `x` of arity `n`: `x` if it is a sort, `(x n)` if a sort constructor.
sortParam :: String -> Int -> SExpr
sortParam x 0 = Atom x
sortParam x n = List [Atom x, Atom (show n)]

-- | Names for the sort parameters of polymorphic sorts: `A` to `Z`, then `A1` and so on.
paramNames :: [String]
paramNames = [ c : n | n <- "" : (show <$> [1 :: Int ..]), c <- ['A' .. 'Z'] ]

tyconName :: F.FTycon -> String
tyconName = F.symbolString . F.symbol

-- | The name of a sort constructor as `sort` writes it: LF's list as `list`.
tyconText :: F.FTycon -> String
tyconText c = if F.isListTC c then "list" else tyconName c

binders :: [(F.Symbol, F.Sort)] -> Conv SExpr
binders xts = List <$> mapM (\(x, t) -> (\t' -> List [sym' x, t']) <$> sort M.empty [] t) xts

-- | Theory functions with SMT-LIB's or cvc5's names, or ours: LF's `lfDiv` and `lfMod` are SMT-LIB's `div` and
-- `mod`, which are our `/` and `mod` on `Int`. LH declares those two, and `item` drops their declarations.
renamed :: [(String, String)]
renamed =
  [ ("lfDiv", "/"), ("lfMod", "mod")
  , ("Set_sng", "set.singleton"), ("Set_cup", "set.union"), ("Set_cap", "set.inter"), ("Set_dif", "set.minus")
  , ("Set_mem", "set.member"), ("Set_sub", "set.subset"), ("Map_select", "select"), ("Map_store", "store")
  , ("Bag_sng", "bag"), ("Bag_count", "bag.count"), ("Bag_union", "bag.union_disjoint")
  , ("Bag_union_max", "bag.union_max"), ("Bag_inter_min", "bag.inter_min"), ("Bag_sub", "bag.subbag")
  , ("strLen", "str.len"), ("strConcat", "str.++"), ("strPrefixOf", "str.prefixof"), ("strSuffixOf", "str.suffixof")
  , ("strContains", "str.contains"), ("subString", "str.substr"), ("concatString", "str.++") ]

-- | Whether `x` is a function of LF's theories that `app` writes as one of ours, so that LH's declaration of it is
-- dropped.
theoryFun :: String -> Bool
theoryFun x = isJust (lookup x renamed) || x `elem` ["Set_empty", "Set_emp", "Bag_empty"]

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
  F.ELam (x, t) b -> list [pure (Atom "lam"), (\t' -> List [sym' x, t']) <$> sort M.empty [] t, expr b]
  F.PAnd [] -> pure (Atom "true")
  F.POr [] -> pure (Atom "false")
  F.PAnd es -> list (pure (Atom "and") : (expr <$> es))
  F.POr es -> list (pure (Atom "or") : (expr <$> es))
  F.PNot a -> list [pure (Atom "not"), expr a]
  F.PImp a b -> list [pure (Atom "=>"), expr a, expr b]
  F.PIff a b -> list [pure (Atom "<=>"), expr a, expr b]
  F.PAtom r a b -> (\r' -> list [pure (Atom r'), expr a, expr b]) =<< brel r
  F.PAll [] b -> expr b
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
  (F.EVar x, [n]) | F.symbolString x == "Bag_empty" -> case n of
    F.ECon (F.I 0) -> pure (Atom "bag.empty")
    _ -> unsupported ("`Bag_empty` of " ++ F.showpp n ++ ": a bag of no element has no multiplicity but 0")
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
