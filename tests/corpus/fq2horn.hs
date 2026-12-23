{- | Rewrites a query that liquid-haskell saved with `--save`, in liquid-fixpoint's `.fq` syntax, as a Horn query in
LF's `.smt2` syntax, the one flux writes; and rewrites a Horn query, flux's or LH's, in ours (see `Lf2Smt.hs`).

Usage: fq2horn FILE.fq            writes the Horn query to stdout
       fq2horn FILE.fq LF OUT     writes the Horn query to LF, and in our syntax to OUT, from the query in memory,
                                  with the sort variables of qualifiers as holes, and with the kvars' sort
                                  parameters, which LF lacks; if it can't be written in ours, LF is written and the
                                  exit code is 4
       fq2horn --flags FILE.fq    prints, one per line, the LF flags of the options LH solved FILE with
       fq2horn --smt IN OUT [DIRECTIVE]
                                  writes the Horn query IN in our syntax to OUT, with `;@ DIRECTIVE` first if given. A
                                  form it doesn't convert is an error (exit 2)

The query is read from FILE.bfq, which LH saves beside FILE.fq, if it is there: LF's `.fq` printer and parser don't
always agree, so the `.fq` can fail to parse, or parse to another query. The `.fq` gives the options.

LH writes its options to the first line of the `.fq`, as a comment, `// Config {..}`, and nowhere else: LF solving the
`.fq` alone can answer otherwise. `--flags` gives them as LF's command-line flags, and the Horn query carries them as
`(fixpoint "--flag")` items, but `--non-lin-cuts`: LF's Horn reader would take more kvars for non-linear, so the query
cuts, `(cut $k)`, the kvars that LF cuts for it, which it counts in the query after its own steps before solving
(slicing, `convertFormat`, `sanitize`, ...). An option that only PLE reads is left out; a query that needs PLE,
`rewriteAxioms`, is refused (exit 3), as is an option this program doesn't know (exit 2).

The constraints are LH's, as LH emitted them: none of LF's own steps before solving goes over them, as LF takes them
when it solves the Horn query. In LF's `.fq` an environment is a set of binders, and a name is one SMT symbol. Then

* each constraint is the binders of its environment, in the order of their ids, which LH gives them as it extends its
  typing context, so that a binder's refinement mentions only binders before it, then its left-hand side, as a binder
  named by its value variable, around its right-hand side. Constraints whose binders share a prefix share the
  `forall`s of that prefix;
* a binder with the name of a global (a constant, or a datatype's constructor or field, as LH binds its
  constructors), or of an earlier binder of the constraint of the same sort, is that symbol, and its refinement a
  fact about it: it is a binder of a fresh name that nothing mentions, `x##factN`, or none if the refinement is
  `true`. A binder with an earlier binder's name and another sort is a variable of its own, as LF's `renameAll` renames
  such binders apart;
* a kvar's parameters are its value variables, then the names of the binders of its well-formedness environment, in
  the order of their ids, each once, of its last binder's sort, but those of globals, which are the globals wherever
  the kvar is used. Without `--allowho` it has no parameters of function sorts but its value variables, as LF's
  `sanitize` drops those binders from its environment; nor those that LF's `restrictKVarDomain` deletes, which a
  substitution gives something but a variable of the constraint's environment, as LF's Horn reader takes a kvar's
  parameters as given. Its application `$k[su]` passes, for each parameter `x`, `su(x)` if `su` has it, and else `x`
  itself; a substitution of a name that isn't a parameter means nothing, and is dropped;
* a symbol that isn't plain is encoded, as LF's `.fq` printer does it, as `GHC.Internal.Tuple.()` is
  `GHC.Internal.Tuple.$40$$41$`, but LF's list constructor `[]`, which its printer writes as `list`;
* in LF's Horn syntax, an uninterpreted sort applied to sorts, `(m a)`, as of a rigid type variable `m` of LH, is a
  sort constructor's, `(Obj$m a)`, as LF's Horn parser reads an uninterpreted sort only alone; ours writes `(m a)`,
  with `m` a sort constructor (see `sortDecls` in `Lf2Smt.hs`). Real multiplication and division, `*.` and `/.`, are
  `*` and `/`, which LF takes as real ones on fractional operands, as LF's Horn parser reads neither;
* a type variable `a` of LH that a class constraint makes numeric, which LH marks with a binder named `a` of sort
  `num` or `frac`, is also a constant of that sort, as LF's Horn reader renames a kvar's parameters, and LF looks
  the binder up by name to check `v >= 0` for a `v` of sort `a`. In ours, such an `a` is `Int`, or `Real` if
  `frac` (see `numericSorts` in `Lf2Smt.hs`), as LH's specs equate its values with integers, and the marks are
  dropped (see `pruned`);
* a binder's name that a constraint mentions out of the binder's scope, as a kvar's parameter that the application
  doesn't give, is bound around the whole constraint, of the binder's sort and refinement `true`: LF declares each
  binder's name as an SMT constant, which nothing constrains there. It isn't a constant, which LF would give the
  qualifiers of every kvar, but if of a function sort, which LF's Horn syntax can't write as a binder's;
* LF's names of string literals, `lit$..`, aren't declared, as `sanitize` declares them from the literals;
* PLE's items, `define`, `match` and `expand`, and local rewrites are dropped, as nothing reads them without PLE;
* a sort variable applied to sorts, as in LH's `len :: f a -> Int`, written `(@(1) @(0))`, can't be written in LF's
  Horn syntax: there, each becomes a fresh sort variable of its own, so `len` takes any sort, which generalizes the
  query. Ours writes it as `(par (A (B 1)) (func ((B A)) Int))`, a sort variable that is a sort constructor;
* the kvars' type substitutions, `$k[@a:=int]`, which only change the sorts in qualifier instances, are dropped from
  the Horn query, which can't write them. In ours, each type variable that a kvar's substitutions instantiate, and
  that its sorts mention, is a sort parameter of the kvar, `(var $k (par (a) ..))`, which each application
  instantiates as its arguments' sorts say, as LF's substitution does;
* a negative sort variable, `@(-1)`, which LF quantifies at each occurrence of the symbol whose sort has it, is
  bound by the symbol's sort, `(func n ..)`, as LF's Horn syntax can't write it;
* in LF's Horn syntax, `(func n ..)` binds `@(0)..@(n-1)`, so a polymorphic sort inside another can't name the outer
  one's variables: in a symbol's sort, as of a class's dictionary constructor, each inner `func` moves its variables
  to the outer one, which makes a rank-2 sort rank-1 and so generalizes it.

A sort that these rewrites don't reach and that LF's Horn syntax can't write, such as an applied sort variable in a
datatype or an expression, is an error (exit 2).

It must be built against the liquid-fixpoint that LH uses, the one in LH's checkout, as `gen.py lh` does.
-}
module Main (main) where

import           Control.Monad                  (forM, unless)
import           Data.Bifunctor                 (first)
import           Data.Char                      (isSpace)
import qualified Data.HashMap.Strict            as HM
import qualified Data.HashSet                   as HS
import qualified Data.ByteString                as B
import           Data.List                      (isSuffixOf, sortOn, stripPrefix)
import qualified Data.Map.Strict                as Map
import qualified Data.Set                       as Set
import           Data.Generics                  (Data, extQ, extT, gmapQ, gmapT, listify, mkT)
import           Data.Maybe                     (fromMaybe)
import           System.Environment             (getArgs)
import           System.Exit                    (exitWith, ExitCode (..))
import           System.IO                      (IOMode (..), hGetContents, hPutStr, hPutStrLn, hSetEncoding,
                                                 openFile, stderr, utf8, withFile)
import qualified Data.Store                     as Store
import           System.Directory               (doesFileExist)
import qualified Text.PrettyPrint.HughesPJ      as P

import qualified Language.Fixpoint.Horn.Types   as H
import           Language.Fixpoint.Graph.Deps   (slice)
import           Language.Fixpoint.Parse        (rr')
import           Language.Fixpoint.Solver.EnvironmentReduction (reduceEnvironments, simplifyBindings)
import           Language.Fixpoint.Solver.Sanitize (sanitize)
import           Language.Fixpoint.Solver.UniqifyBinds (renameAll)
import           Language.Fixpoint.Solver.UniqifyKVars (wfcUniqify)
import qualified Language.Fixpoint.Types        as F
import qualified Language.Fixpoint.Types.Config as C
import qualified Language.Fixpoint.Types.Visitor as V

import           Lf2Smt                         (Item (..), isFunctionSort, itemsToSmt, lf2smt)

data Failure = Unsupported String | NeedsPle

type Conv = Either Failure

unsupported :: String -> Conv a
unsupported = Left . Unsupported

main :: IO ()
main = do
  args <- getArgs
  case args of
    ["--flags", file]         -> readFile file >>= run (pure . unlines) . flagsOf
    "--smt" : src : dst : more -> smt src dst more
    [file]                    -> withQuery file (fmap (uncurry render))
    [file, lf, out]           -> withQuery file (>>= both file lf out)
    _                         -> die 2 usage
  where
    run k = either failed (\flags -> k flags >>= putStr)
    withQuery file k = readFile file >>= \src -> run (k . horn file src) (flagsOf src)
    usage = "usage: fq2horn [--flags] FILE.fq | fq2horn FILE.fq LF OUT | fq2horn --smt IN OUT [DIRECTIVE]"

-- | Writes the Horn query of `file`, given with its flags, to `lf`, and in our syntax to `out`.
both :: FilePath -> FilePath -> FilePath -> ([String], Horn) -> IO String
both file lf out (flags, h) = do
  writeUtf8 lf (render flags h)
  case itemsToSmt True (items flags h) of
    Left err  -> hPutStrLn stderr (file ++ ": " ++ err) >> exitWith (ExitFailure 4)
    Right text -> writeUtf8 out text >> pure ""

-- | The items of the Horn query, as `Lf2Smt` reads them from the text `render` writes: in its order, with the kvars'
-- names and sorts as `render` writes them, and their self parameters as LF's reader takes them.
items :: [String] -> Horn -> [Item]
items flags (Horn quals vars cons dis defs dat kuts cstr tyvars) = concat
  [ IOpt <$> flags, IQual <$> quals, (\v -> IVar (tyVars v) (var v)) <$> vars, uncurry ICon <$> cons
  , uncurry IDis <$> dis
  , IFun <$> defs, IData <$> dat, ICut <$> kuts, [ICstr (H.NoTag <$ cstr)] ]
  where
    sorts = Map.fromSet parseableSort (Set.fromList (concatMap H.hvArgs vars))
    var (H.HVar k ts n _) = H.HVar (safeSymbol k) ((sorts Map.!) <$> ts) (self n ts) H.NoTag
    self n ts = if n == 1 then min 1 (length ts) else n
    tyVars v = safeSymbol <$> Map.findWithDefault [] (H.hvName v) tyvars

-- | Writes `text` to the file `path`, in UTF-8.
writeUtf8 :: FilePath -> String -> IO ()
writeUtf8 path text = withFile path WriteMode (\o -> hSetEncoding o utf8 >> hPutStr o text)

-- | Converts the Horn query `src` to ours, as `dst`, with `;@ directive` first if one is given.
smt :: FilePath -> FilePath -> [String] -> IO ()
smt src dst directive = do
  h <- openFile src ReadMode
  hSetEncoding h utf8
  text <- hGetContents h
  result <- lf2smt src text
  case (result, directive) of
    (Left err, _)    -> hPutStrLn stderr (src ++ ": " ++ err) >> exitWith (ExitFailure 2)
    (Right out, [])  -> writeUtf8 dst out
    (Right out, [d]) -> writeUtf8 dst (";@ " ++ d ++ "\n" ++ out)
    _                -> die 2 "fq2horn --smt takes one directive at most"

failed :: Failure -> IO a
failed (Unsupported msg) = die 2 ("unsupported: " ++ msg)
failed NeedsPle          = die 3 "needs PLE"

die :: Int -> String -> IO a
die code msg = hPutStrLn stderr ("fq2horn: " ++ msg) >> exitWith (ExitFailure code)

-- | Reads and converts the query, given LH's flags; with the flags the Horn query carries.
horn :: FilePath -> String -> [String] -> IO ([String], Horn)
horn file src flags = do
  fi <- readQuery file src
  cfg <- C.withPragmas C.defConfig flags
  let flags' = filter (not . nonLinFlag) flags
  either failed (pure . (,) flags') (cuts cfg flags fi >>= convert (C.allowHO cfg) fi)

-- | Whether LH's flags cut the kvars that LF calls non-linear, those that occur twice in a constraint's environment.
-- LF's Horn reader makes a copy of a constraint's last binder its left-hand side, and so makes every kvar in that
-- binder non-linear: the Horn query cuts the original's non-linear kvars, `(cut $k)`, in place of the flag.
nonLin :: [String] -> Bool
nonLin = any nonLinFlag

nonLinFlag :: String -> Bool
nonLinFlag = (== "--non-lin-cuts")

-- | The kvars that the Horn query cuts: the query's, and, if LH's flags cut the non-linear ones, those, which LF
-- counts in the query as it solves it, after its own steps.
cuts :: C.Config -> [String] -> F.FInfo () -> Conv [F.KVar]
cuts cfg flags fi
  | nonLin flags = do
      si <- first Unsupported (simplify cfg fi)
      pure (given ++ [ k | c <- HM.elems (F.cm si), (k, n) <- V.envKVarsN (F.bs si) c, n >= 2 ])
  | otherwise    = pure given
  where
    given = HS.toList (F.ksVars (F.kuts fi))

-- | The query of FILE.fq, whose text is given, from FILE.bfq if there is one.
readQuery :: FilePath -> String -> IO (F.FInfo ())
readQuery file src = do
  let bfq = maybe file ((++ ".bfq") . reverse) (stripPrefix (reverse ".fq") (reverse file))
  binary <- doesFileExist bfq
  if binary
    then B.readFile bfq >>= either (die 2 . ("can't decode " ++) . (bfq ++) . (": " ++) . show) pure . Store.decode
    else do
      let fio = rr' file src :: F.FInfoWithOpts ()
      unless (null (F.fioOpts fio)) $ die 2 ("unsupported: options in the query: " ++ unwords (F.fioOpts fio))
      pure (F.fioFI fio)

--------------------------------------------------------------------------------------------------------------------
-- Options
--------------------------------------------------------------------------------------------------------------------

-- | What a field of LF's `Config` is to the query.
data Field
  = Switch String  -- ^ an option, given by this flag when the field is `True`
  | Arg String     -- ^ an option, given by this flag with the field's value
  | Ignored        -- ^ not an option of the query: how to run, report or save
  | PleOnly        -- ^ an option that only PLE reads

field :: String -> Maybe Field
field name = lookup name fields
  where
    fields =
      [ ("defunction", Switch "--defunction"), ("linear", Switch "--linear")
      , ("noStringTheory", Switch "--no-string-theory"), ("allowHO", Switch "--allowho")
      , ("allowHOqs", Switch "--allowhoqs"), ("etaElim", Switch "--eta-elim"), ("autoKuts", Switch "--auto-kuts")
      , ("nonLinCuts", Switch "--non-lin-cuts"), ("noslice", Switch "--noslice")
      , ("noEnvReduction", Switch "--no-env-reduction"), ("inlineANFBinds", Switch "--inline-anf-binds")
      , ("extensionality", Switch "--extensionality"), ("explicitKvars", Switch "--explicit-kvars")
      , ("eliminate", Arg "--eliminate"), ("scrape", Arg "--scrape"), ("solver", Arg "--solver")
      , ("elimBound", Arg "--elimBound"), ("smtTimeout", Arg "--smtTimeout")
      ] ++
      [ (f, Ignored) | f <- [ "srcFile", "cores", "minPartSize", "maxPartSize", "solverPath", "elimStats"
                            , "solverStats", "metadata", "stats", "parts", "save", "saveBfqOnError", "saveDir"
                            , "minimize", "minimizeQs", "minimizeKs", "minimalSol", "checkCstr", "stdin", "json"
                            , "sortedSolution" ] ] ++
      [ (f, PleOnly) | f <- [ "pleUndecGuards", "interpreter", "etabeta", "localRewrites", "rwTermination"
                            , "fuel", "restOrdering" ] ]

-- | The flags of the options in the query's `// Config {..}` line that differ from LF's defaults.
flagsOf :: String -> Conv [String]
flagsOf src = do
  given <- case lines src of
    l : _ | Just body <- stripPrefix "// " l -> configFields body
    _ -> unsupported "no `// Config {..}` line"
  defaults <- configFields (show C.defConfig)
  let changed = [ (k, v) | (k, v) <- given, lookup k defaults /= Just v ]
  if lookup "rewriteAxioms" changed == Just "True"
    then Left NeedsPle
    else concat <$> mapM flag (filter ((/= "rewriteAxioms") . fst) changed)

flag :: (String, String) -> Conv [String]
flag (k, v) = case (field k, v) of
  (Just (Switch f), "True") -> pure [f]
  (Just (Arg f), _)
    | v == "Nothing"                    -> bad
    | Just n <- stripPrefix "Just " v   -> pure [f ++ "=" ++ n]
    | otherwise                         -> pure [f ++ "=" ++ v]
  (Just Ignored, _) -> pure []
  (Just PleOnly, _) -> pure []
  _                 -> bad
  where
    bad = unsupported ("option " ++ k ++ " = " ++ v)

-- | The fields of a `Config {k = v, ..}`, as `show` writes it.
configFields :: String -> Conv [(String, String)]
configFields s = case stripPrefix "Config {" s of
  Just rest | "}" `isSuffixOf` rest -> mapM keyValue (splitTop (init rest))
  _ -> unsupported ("not a Config: " ++ take 40 s)
  where
    keyValue kv = case breakOn " = " kv of
      Just (k, v) -> pure (trim k, trim v)
      Nothing     -> unsupported ("config field " ++ kv)

-- | Splits at the commas outside quotes and brackets.
splitTop :: String -> [String]
splitTop = go (0 :: Int) False ""
  where
    go _ _ acc []                   = [reverse acc]
    go d q acc ('\\' : c : cs) | q  = go d q (c : '\\' : acc) cs
    go d q acc ('"' : cs)           = go d (not q) ('"' : acc) cs
    go d False acc (c : cs)
      | c `elem` "([{"              = go (d + 1) False (c : acc) cs
      | c `elem` ")]}"              = go (d - 1) False (c : acc) cs
      | c == ',' && d == 0          = reverse acc : go d False "" cs
    go d q acc (c : cs)             = go d q (c : acc) cs

breakOn :: String -> String -> Maybe (String, String)
breakOn sep = go ""
  where
    go _ [] = Nothing
    go acc s@(c : cs)
      | Just rest <- stripPrefix sep s = Just (reverse acc, rest)
      | otherwise                      = go (c : acc) cs

trim :: String -> String
trim = f . f where f = reverse . dropWhile isSpace

--------------------------------------------------------------------------------------------------------------------
-- LF's steps before solving
--------------------------------------------------------------------------------------------------------------------

-- | The query as LF solves it, after its own steps, in which LF counts the non-linear kvars.
simplify :: C.Config -> F.FInfo () -> Either String (F.SInfo ())
simplify cfg fi = do
  let fi0 = slice cfg fi
      fi1 = reduce fi0 { F.quals = F.remakeQual <$> F.quals fi0 }
  si <- first F.showpp (sanitize cfg (F.convertFormat fi1))
  pure (renameAll (wfcUniqify si))
  where
    reduce
      | C.noEnvReduction cfg = id
      | otherwise            = reduceEnvironments . simplifyBindings cfg

--------------------------------------------------------------------------------------------------------------------
-- Conversion
--------------------------------------------------------------------------------------------------------------------

-- | A kvar's parameters, by name, and its declaration.
data KInfo = KInfo
  { kParams :: [F.Symbol]
  , kVar    :: H.Var ()
  }

type KEnv = HM.HashMap F.KVar KInfo

-- | The items of the Horn query, all but the options.
data Horn = Horn
  { hQuals  :: [F.Qualifier]
  , hVars   :: [H.Var ()]
  , hCons   :: [(F.Symbol, F.Sort)]
  , hDis    :: [(F.Symbol, F.Sort)]
  , hDefs   :: [F.Equation]
  , hData   :: [F.DataDecl]
  , hCuts   :: [F.KVar]
  , hCstr   :: H.Cstr ()
  , hTyVars :: Map.Map F.Symbol [F.Symbol]  -- ^ for each kvar, the type variables its applications instantiate
  }
  deriving (Data)

-- | The Horn query of LH's query, with the given kvars cut. The rewrites for LF's Horn parser, which `writable` doesn't
-- depend on, go over the binders and heads before they make the constraint, where a binder occurs once for each of the
-- branches it is on, over the kvars' declarations as `render` writes them, as a kvar's parameters are a whole
-- environment of LH, with few sorts, and over the rest as it is written. With `allowHo`, LF's `--allowho`, the kvars
-- keep their parameters of function sorts.
convert :: Bool -> F.FInfo () -> [F.KVar] -> Conv Horn
convert allowHo fi kuts = do
  unless (null (F.asserts fi)) $ unsupported "axioms"
  let globs = globals fi
      ks = kenv allowHo globs fi
  ps <- paths ks fi
  let free = outOfScope fi globs ps
      h = hornItems fi ks kuts [ xt | xt@(_, t) <- free, isFunctionSort t ]
      declared = HS.fromList (fst <$> hCons h)
      roots = [ xt | xt@(x, t) <- free, not (isFunctionSort t), not (HS.member x declared) ]
  writable (forLf h)
  writable [ (x, erasedSort t) | (x, t) <- roots ]
  writablePaths ps
  let cstr = rootBinders (parseable roots) (constraints (HS.map safeSymbol globs) (parseablePaths ps))
  pure (parseable h { hVars = [], hTyVars = Map.empty }) { hVars = hVars h, hTyVars = hTyVars h, hCstr = cstr }

-- | The items of the Horn query but its constraint, given its kvars, the kvars it cuts and the constants it needs
-- besides the query's.
hornItems :: F.FInfo () -> KEnv -> [F.KVar] -> [(F.Symbol, F.Sort)] -> Horn
hornItems fi ks kuts free = Horn
  { hQuals = eraseQual . F.remakeQual <$> F.quals fi
  , hVars  = kVar <$> sortOn (H.hvName . kVar) (HM.elems ks)
  , hCons  = nubOn fst (constants (F.gLits fi) ++ numericObjs fi ++ free)
  , hDis   = constants (F.dLits fi)
  , hDefs  = eraseEqn <$> defs
  , hData  = F.ddecls fi
  , hCuts  = nubOn F.kv (sortOn F.kv kuts)
  , hCstr  = H.CAnd []
  , hTyVars = kvarTyVars fi
  }
  where
    F.MkDefinedFuns defs = F.defns fi

-- | For each kvar, the type variables that its substitutions of type variables, `$k[@a:=int]`, instantiate, in any
-- application. LF instantiates them in the kvar's qualifier instances at each application; the Horn query, whose
-- reader drops them, can't say it, and ours makes them the kvar's sort parameters.
kvarTyVars :: F.FInfo () -> Map.Map F.Symbol [F.Symbol]
kvarTyVars fi = Map.map (Set.toList . Set.fromList) (Map.fromListWith (++) tyvars)
  where
    tyvars = [ (F.kv k, HM.keys tsu) | F.PKVar k tsu _ <- apps ]
    refts = [ F.sr_reft sr | (_, (_, sr, _)) <- F.bindEnvToList (F.bs fi) ]
         ++ concat [ [F.sr_reft (F.slhs c), F.sr_reft (F.srhs c)] | c <- HM.elems (F.cm fi) ]
    apps = concatMap (listify isPKVar . F.reftPred) refts
    isPKVar :: F.Expr -> Bool
    isPKVar F.PKVar {} = True
    isPKVar _          = False

-- | The query with what LF's Horn printer writes but its parser can't read rewritten: names, uninterpreted sorts
-- applied to sorts, the operators of real arithmetic, and negative numbers. It goes down to the symbols, sorts and sort
-- constructors, and rewrites each whole.
parseable :: Data a => a -> a
parseable = gmapT parseable `extT` safeSymbol `extT` parseableSort `extT` safeTycon `extT` realOp `extT` parseableExpr

-- | An expression with its negative numbers negated, as LF's Horn parser reads `(- 1)` but not `-1`, which its printer
-- writes.
parseableExpr :: F.Expr -> F.Expr
parseableExpr e = case gmapT parseable e of
  F.ECon (F.I n) | n < 0 -> F.ENeg (F.ECon (F.I (negate n)))
  F.ECon (F.R d) | d < 0 -> F.ENeg (F.ECon (F.R (negate d)))
  e'                     -> e'

parseableSort :: F.Sort -> F.Sort
parseableSort (F.FObj x)            = F.FObj (safeSymbol x)
parseableSort (F.FTC c)             = F.FTC (safeTycon c)
parseableSort t                     = mapChildren parseableSort t

-- | The binders and heads with the rewrites of `parseable`, each apart.
parseablePaths :: Paths -> Paths
parseablePaths (Paths hbinds heads) = Paths (parseable <$> hbinds) [ (path, parseable h) | (path, h) <- heads ]

-- | Fails on a binder or head that LF's Horn syntax can't write, as `cstrLines` writes it.
writablePaths :: Paths -> Conv ()
writablePaths (Paths hbinds heads) = mapM_ (writable . erasedBind) (Map.elems hbinds) >> mapM_ (writable . snd) heads

-- | A symbol as LF's `.fq` printer writes it: as it is if it's plain, and else encoded, as `GHC.Internal.Tuple.()` is
-- `GHC.Internal.Tuple.$40$$41$`. LF's Horn printer writes symbols as they are, which a `(` breaks.
safeSymbol :: F.Symbol -> F.Symbol
safeSymbol x
  | F.symbolSafeText x == F.symbolText x = x
  | otherwise                            = F.symbol (P.render (F.toFix x))

-- | A sort constructor with its symbol encoded, but LF's list, `[]`, which LF's printer writes as `list`.
safeTycon :: F.FTycon -> F.FTycon
safeTycon c
  | F.isListTC c = c
  | otherwise    = gmapT (mkT (fmap safeSymbol :: F.LocSymbol -> F.LocSymbol)) c

-- | `a` with each uninterpreted sort `m` applied to sorts, `(m a)`, as of a rigid type variable `m` of LH, as a sort
-- constructor's, `(Obj$m a)`, as LF's Horn parser reads an uninterpreted sort only alone. LF gives both the same SMT
-- sort, and unifies both alike. Ours writes `(m a)`.
objSorts :: Data a => a -> a
objSorts = gmapT objSorts `extT` go `extT` (id :: F.Symbol -> F.Symbol)
  where
    go (F.FApp (F.FObj m) t) = F.FApp (objSort m) (go t)
    go t                     = mapChildren go t

-- | The sort constructor `Obj$m` for the uninterpreted sort `m` (see `objSorts`).
objSort :: F.Symbol -> F.Sort
objSort m = F.fTyconSort (F.symbolFTycon (F.dummyLoc (F.symbol ("Obj$" <> F.symbolString m))))

-- | Real multiplication and division as LF's Horn parser reads them, `*` and `/`, which LF takes as real ones on
-- fractional operands. Its parser tries `*` and `/` before `*.` and `/.`, so it reads neither.
realOp :: F.Bop -> F.Bop
realOp F.RTimes = F.Times
realOp F.RDiv   = F.Div
realOp o        = o

-- | The type variables of LH that its class constraints make numeric, as constants. LH marks a type variable `a` as
-- numeric with a binder named `a` of sort `num` or `frac`, where `a` is an uninterpreted sort, which LF looks up by
-- name to check `v >= 0` for a `v` of sort `a`. LF's Horn reader renames a kvar's parameters by position, so a
-- qualifier instance in a kvar would no longer see it: a constant it sees everywhere.
numericObjs :: F.FInfo () -> [(F.Symbol, F.Sort)]
numericObjs fi = Map.toList (Map.fromListWith max [ (x, t) | (x, t) <- binds, t `elem` [F.FNum, F.FFrac]
                                                         , HS.member x objs ])
  where
    binds = [ (x, F.sr_sort sr) | (_, (x, sr, _)) <- F.bindEnvToList (F.bs fi) ]
    objs  = HS.fromList [ x | F.FObj x <- listify isObj (snd <$> binds) ]
    isObj (F.FObj _) = True
    isObj _          = False

-- | Constants, but LF's names of string literals, `lit$..`, which `sanitize` declares for each literal in the query.
constants :: F.SEnv F.Sort -> [(F.Symbol, F.Sort)]
constants env = [ (x, symbolSort t) | (x, t) <- sortOn fst (F.toListSEnv env), not (F.isLitSymbol x) ]

-- | The kvars, with their parameters. Without `allowHo` a kvar has no parameters of function sorts but its value
-- variables, nor a name whose binder in scope has one, as LF's `sanitize` drops the binders of function sorts from
-- the kvars' environments, and its qualifiers never take them: a Horn query, which gives every parameter in each
-- application, would otherwise give LH's functions, about a hundred of them in a big module, to each kvar. Nor has
-- it the parameters that LF's `restrictKVarDomain` deletes (see `badParams`).
kenv :: Bool -> HS.HashSet F.Symbol -> F.FInfo () -> KEnv
kenv allowHo globs fi = HM.fromList [ (k, kinfo k w) | (k, w) <- HM.toList (F.ws fi) ]
  where
    bad = badParams allowHo fi
    kinfo k w =
      let vvs = F.wvvs w
          env = [ (x, F.sr_sort sr) | (x, sr) <- binders fi (F.wenv w) ]
          xts = vvs ++ filter (kept k) (envParams globs (fst <$> vvs) env)
       in KInfo (fst <$> xts) (H.HVar (F.kv k) (snd <$> xts) (length vvs) ())
    kept k (x, t) = (allowHo || not (isFunctionSort t)) && not (HS.member x (HM.lookupDefault HS.empty k bad))

-- | The parameters of each kvar that LF's `restrictKVarDomain` deletes from its environment before it solves a `.fq`:
-- those that a substitution gives something but a variable of the constraint's environment, where LF reads a kvar
-- only as a conjunct of a binder's refinement, whose value variable is then in the environment too, or as the whole
-- right-hand side. LH's substitutions give names that are in no environment, or none at all, which LF doesn't sort
-- then, while its Horn reader, which takes a kvar's parameters as given, sorts every argument.
badParams :: Bool -> F.FInfo () -> HM.HashMap F.KVar (HS.HashSet F.Symbol)
badParams allowHo fi = HM.fromListWith HS.union
  [ (k, HS.singleton x) | c <- HM.elems (F.cm fi)
                        , let env = cstrEnv allowHo fi c
                        , (v, k, su) <- cstrKSubsts fi c
                        , (x, e) <- HM.toList (F.fromKVarSubst su)
                        , badArg (maybe env (`HS.insert` env) v) e ]

-- | The names of a constraint's environment, as LF's `sanitize` leaves it: its left-hand side is a binder, and
-- `dropFuncSortedShadowedBinders` drops a binder of a higher-order sort that has a constant's name.
cstrEnv :: Bool -> F.FInfo () -> F.SubC () -> HS.HashSet F.Symbol
cstrEnv allowHo fi c = HS.fromList (lhsName c : [ x | (x, sr) <- binders fi (F.senv c), kept x (F.sr_sort sr) ])
  where
    kept x t = allowHo || F.isFirstOrder t || not (F.memberSEnv x (F.gLits fi))

-- | The kvars of a constraint that `restrictKVarDomain` reads, with their substitutions and the value variable of the
-- refinement they are in, if a binder's.
cstrKSubsts :: F.FInfo () -> F.SubC () -> [(Maybe F.Symbol, F.KVar, F.KVarSubst F.Symbol F.Symbol)]
cstrKSubsts fi c = lhs ++ rhs
  where
    lhs = [ (Just v, k, su) | (_, sr) <- binders fi (F.senv c) ++ [(lhsName c, F.slhs c)]
                            , F.Reft (v, F.PKVar k _ su) <- F.reftConjuncts (F.sr_reft sr) ]
    rhs = [ (Nothing, k, su) | F.PKVar k _ su <- [F.reftPred (F.sr_reft (F.srhs c))] ]

badArg :: HS.HashSet F.Symbol -> F.Expr -> Bool
badArg env (F.EVar y) = not (HS.member y env)
badArg _   _          = True

-- | A kvar's parameters from the binders of its environment, given the globals and its value variables. In LF's `.fq`
-- a kvar's parameters are names: a name is one parameter, of the sort of the last binder of the name, the one in scope
-- where the kvar is used, and none if a value variable or a global has it, as it is then that symbol everywhere.
envParams :: HS.HashSet F.Symbol -> [F.Symbol] -> [(F.Symbol, F.Sort)] -> [(F.Symbol, F.Sort)]
envParams globs vvs xts = reverse (nubOn fst (reverse [ xt | xt@(x, _) <- xts, x `notElem` vvs
                                                           , not (HS.member x globs) ]))

-- | The binders of an environment, in the order of their ids.
binders :: F.FInfo () -> F.IBindEnv -> [(F.Symbol, F.SortedReft)]
binders fi env = [ bind fi i | i <- ids env ]

bind :: F.FInfo () -> F.BindId -> (F.Symbol, F.SortedReft)
bind fi i = let (x, sr, _) = F.lookupBindEnv i (F.bs fi) in (x, sr)

ids :: F.IBindEnv -> [F.BindId]
ids = sortOn id . F.elemsIBindEnv

-- | A binder's refinement, with its value variable renamed to the binder.
bindPred :: KEnv -> (F.Symbol, F.SortedReft) -> Conv H.Pred
bindPred ks (x, sr) = hornPred ks (F.subst1 p (v, F.EVar x))
  where
    F.Reft (v, p) = F.sr_reft sr

-- | A refinement as a Horn predicate: its kvar applications, conjuncts at the top, apart.
hornPred :: KEnv -> F.Expr -> Conv H.Pred
hornPred ks e = do
  ps <- mapM conjunct (conjuncts e)
  pure $ case ps of
    []  -> H.Reft F.PTrue
    [p] -> p
    _   -> H.PAnd ps
  where
    conjunct (F.PKVar k _ su) = kvarApp ks k su
    conjunct p
      | HM.null (F.exprKVars p) = pure (H.Reft p)
      | otherwise               = unsupported ("a kvar under " ++ F.showpp p)

conjuncts :: F.Expr -> [F.Expr]
conjuncts (F.PAnd ps) = concatMap conjuncts ps
conjuncts F.PTrue     = []
conjuncts p           = [p]

kvarApp :: KEnv -> F.KVar -> F.KVarSubst F.Symbol F.Symbol -> Conv H.Pred
kvarApp ks k su = case HM.lookup k ks of
  Nothing -> unsupported ("kvar " ++ F.showpp k ++ " has no well-formedness constraint")
  Just ki -> pure (H.Var (F.kv k) [ HM.lookupDefault (F.EVar x) x m | x <- kParams ki ])
  where
    m = F.fromKVarSubst su

-- | A binder of a constraint: one of its environment, by its id, or its left-hand side, which comes after them, by the
-- constraint's id.
data Key = EnvBind F.BindId | LhsBind F.SubcId
  deriving (Eq, Ord)

-- | A trie of constraints, by the keys of their binders, in order: the binders of a path are those of its
-- constraints.
data Trie = Trie (Map.Map Key Trie) [H.Cstr ()]

-- | The trie of the constraints, each given as the path of its binders.
trie :: [([Key], H.Cstr ())] -> Trie
trie pcs = Trie (trie . reverse <$> byFirst) [ c | ([], c) <- pcs ]
  where
    byFirst = Map.fromListWith (++) [ (k, [(ks, c)]) | (k : ks, c) <- pcs ]

-- | The binders, and the constraints, each as the path of its binders, in order, to its head.
data Paths = Paths (Map.Map Key (H.Bind ())) [([Key], H.Cstr ())]

-- | Each constraint as the binders of its environment, in the order of their ids, which LH gives them as it extends
-- its typing context, so that a refinement mentions only binders before it, then its left-hand side, as a binder
-- named by its value variable, around its right-hand side.
paths :: KEnv -> F.FInfo () -> Conv Paths
paths ks fi = do
  let cs = sortOn fst (HM.toList (F.cm fi))
      used = HS.toList (HS.fromList (concatMap (F.elemsIBindEnv . F.senv . snd) cs))
  envBinds <- forM used $ \i -> (,) (EnvBind i) <$> hornBind ks (bind fi i)
  lhsBinds <- forM cs $ \(n, c) -> (,) (LhsBind n) <$> hornBind ks (lhsName c, F.slhs c)
  heads <- forM cs $ \(n, c) -> do
    p <- hornPred ks (rhsPred c)
    pure ((EnvBind <$> ids (F.senv c)) ++ [LhsBind n], H.Head p ())
  pure (Paths (Map.fromList (envBinds ++ lhsBinds)) heads)

lhsName :: F.SubC () -> F.Symbol
lhsName = F.reftBind . F.sr_reft . F.slhs

-- | A constraint's right-hand side, of its left-hand side's value variable.
rhsPred :: F.SubC () -> F.Expr
rhsPred c = F.subst1 p (v, F.EVar (lhsName c))
  where
    F.Reft (v, p) = F.sr_reft (F.srhs c)

hornBind :: KEnv -> (F.Symbol, F.SortedReft) -> Conv (H.Bind ())
hornBind ks b@(x, sr) = do
  p <- bindPred ks b
  pure (H.Bind x (symbolSort (F.sr_sort sr)) p ())

constraints :: HS.HashSet F.Symbol -> Paths -> H.Cstr ()
constraints globs (Paths hbinds heads) = trieCstr hbinds scope (trie heads)
  where
    scope = HM.fromList [ (x, Nothing) | x <- HS.toList globs ]

-- | The names in scope: a global's, `Nothing`, or a binder's, with its sort.
type Scope = HM.HashMap F.Symbol (Maybe F.Sort)

trieCstr :: Map.Map Key (H.Bind ()) -> Scope -> Trie -> H.Cstr ()
trieCstr hbinds scope (Trie kids cs) = case cs ++ concatMap kid (Map.toList kids) of
  [c] -> c
  cs' -> H.CAnd cs'
  where
    kid (key, t) = scoped key (hbinds Map.! key) scope (\scope' -> trieCstr hbinds scope' t)

-- | A binder around the constraint that the scope it makes gives: a variable of its own, but if a global, or an
-- earlier binder of its sort, has its name. In LF's `.fq` a name is one SMT symbol, so the binder is that symbol, and
-- its refinement a fact about it: a binder of a fresh name that nothing mentions, or none if the refinement is `true`.
-- An earlier binder's name with another sort is a variable of its own, as LF's `renameAll` renames it apart.
scoped :: Key -> H.Bind () -> Scope -> (Scope -> H.Cstr ()) -> [H.Cstr ()]
scoped key b@(H.Bind x t p _) scope inner
  | not (inScope scope x t) = [H.All b (inner (HM.insert x (Just t) scope))]
  | isTrue p                = cstrs (inner scope)
  | otherwise               = [H.All (H.Bind (factName key x) t p ()) (inner scope)]
  where
    cstrs (H.CAnd cs) = cs
    cstrs c           = [c]

inScope :: Scope -> F.Symbol -> F.Sort -> Bool
inScope scope x t = case HM.lookup x scope of
  Just Nothing   -> True
  Just (Just t') -> t' == t
  Nothing        -> False

isTrue :: H.Pred -> Bool
isTrue (H.Reft e)  = F.isTautoPred e
isTrue (H.PAnd ps) = all isTrue ps
isTrue (H.Var _ _) = False

factName :: Key -> F.Symbol -> F.Symbol
factName (EnvBind i) x = F.suffixSymbol x (F.symbol ("fact" ++ show i))
factName (LhsBind n) x = F.suffixSymbol x (F.symbol ("lhsfact" ++ show n))

-- | The names that a constraint mentions but neither binds nor has as globals, with their binders' sorts. LF declares
-- each name of a binder as an SMT constant, which a constraint without the binder can mention, as a kvar's parameter
-- that the application doesn't give, and LF's Horn reader takes a name only in its binder's scope. The Horn query
-- binds them around its constraint (see `rootBinders`).
outOfScope :: F.FInfo () -> HS.HashSet F.Symbol -> Paths -> [(F.Symbol, F.Sort)]
outOfScope fi globs (Paths hbinds heads) = Map.toList (Map.restrictKeys sorts (Set.fromList (concatMap free heads)))
  where
    free (path, H.Head p _) = let bs = (hbinds Map.!) <$> path
                                  scope = HS.fromList (H.bSym <$> bs) `HS.union` globs
                               in [ x | x <- HS.toList (HS.unions (predSyms p : (predSyms . H.bPred <$> bs)))
                                      , not (HS.member x scope) ]
    free _ = []
    sorts = Map.fromList ([ (x, symbolSort (F.sr_sort sr)) | (_, (x, sr, _)) <- F.bindEnvToList (F.bs fi) ]
                          ++ [ (H.bSym b, H.bSort b) | b <- Map.elems hbinds ])

-- | Binders of the names, of no refinement, around the constraint: where a constraint mentions one of them out of its
-- binder's scope, nothing is known of it, as of the SMT constant in LF's `.fq`. They are not constants, which LF
-- would make arguments of every kvar's qualifiers. A name of a function sort stays a constant, as LF's Horn syntax
-- can't write it as a binder's sort, and no qualifier takes it without `--allowhoqs`.
rootBinders :: [(F.Symbol, F.Sort)] -> H.Cstr () -> H.Cstr ()
rootBinders xts c = foldr (\(x, t) -> H.All (H.Bind x t (H.Reft F.PTrue) ())) c xts

nubOn :: Ord b => (a -> b) -> [a] -> [a]
nubOn f = go Set.empty
  where
    go _ [] = []
    go seen (x : xs)
      | Set.member (f x) seen = go seen xs
      | otherwise             = x : go (Set.insert (f x) seen) xs

-- | The names of the constants, and of the datatypes' constructors and fields.
globals :: F.FInfo () -> HS.HashSet F.Symbol
globals fi = HS.fromList (fmap fst (F.toListSEnv (F.gLits fi) ++ F.toListSEnv (F.dLits fi)) ++ dataNames)
  where
    dataNames = concat [ F.symbol c : (F.symbol <$> F.dcFields c) | d <- F.ddecls fi, c <- F.ddCtors d ]

predSyms :: H.Pred -> HS.HashSet F.Symbol
predSyms (H.Reft e)   = F.syms e
predSyms (H.Var _ es) = HS.unions (F.syms <$> es)
predSyms (H.PAnd ps)  = HS.unions (predSyms <$> ps)

--------------------------------------------------------------------------------------------------------------------
-- Sort variables
--------------------------------------------------------------------------------------------------------------------

-- | A sort variable applied to sorts, `(@(i) t..)`.
isApplied :: F.Sort -> Bool
isApplied t = case F.unFApp t of
  F.FVar _ : _ : _ -> True
  _                -> False

isAbs :: F.Sort -> Bool
isAbs (F.FAbs _ _) = True
isAbs _            = False

-- | The children of a sort that aren't the body of an `FAbs`.
innerChildren :: F.Sort -> [F.Sort]
innerChildren (F.FAbs _ _) = []
innerChildren t            = children t

isNegative :: F.Sort -> Bool
isNegative (F.FVar i) = i < 0
isNegative _          = False

-- | Fails on a sort that LF's Horn syntax can't write, that the rewrites below don't reach: an applied sort variable,
-- a negative one, or a polymorphic sort inside another sort.
writable :: Data a => a -> Conv ()
writable h = case unwritable h of
  t : _ -> unsupported ("the sort " ++ F.showpp t)
  []    -> pure ()

-- | The sorts that LF's Horn syntax can't write, going down to the sorts, and not into the symbols.
unwritable :: Data a => a -> [F.Sort]
unwritable = (concat . gmapQ unwritable) `extQ` unwritableSort `extQ` noSorts
  where
    noSorts :: F.Symbol -> [F.Sort]
    noSorts _ = []

unwritableSort :: F.Sort -> [F.Sort]
unwritableSort t
  | isApplied t || isNegative t || any isAbs (innerChildren t) = [t]
  | otherwise                                                  = concatMap unwritableSort (children t)

-- | Rewrites sorts that share their sort variables, as a qualifier's parameters do: each distinct applied sort
-- variable becomes a fresh variable, and then the variables are numbered from 0, in the order they appear.
eraseSorts :: [F.Sort] -> [F.Sort]
eraseSorts ts
  | null applied = ts
  | otherwise    = renumber (replace <$> ts)
  where
    applied = dedup (concatMap appliedIn ts)
    fresh = zip applied (F.FVar <$> [1 + maximum (-1 : concatMap varsIn ts) ..])
    replace t
      | Just v <- lookup t fresh = v
      | otherwise                = mapChildren replace t

-- | The sort of a constant or binder, where `(func n ..)` binds `@(0)..@(n-1)` and so can't name, inside, a variable
-- that an outer `func` binds. Every `FAbs`, even inside a function's argument, moves to the top, renamed apart: a
-- rank-2 sort, as of a class's dictionary constructor, becomes rank-1, which generalizes it. LF quantifies a symbol's
-- negative sort variables, `@(-1)`, at each occurrence of the symbol, as if `FAbs` bound them: they are bound at the
-- top too, and so is a variable that is free under an `FAbs`, as LF's own `.fq` printer and parser make it. Then the
-- variables are numbered from 0, in the order they first appear.
symbolSort :: F.Sort -> F.Sort
symbolSort t
  | not (hasAbs t) && not (any (< 0) (varsIn t)) = t
  | otherwise = polySort (renumberOne (dropAbs t))

-- | `symbolSort`'s sort as LF's Horn syntax can write it: with its applied sort variables erased, as `eraseSorts`
-- does, and the variables numbered from 0 again.
erasedSort :: F.Sort -> F.Sort
erasedSort t
  | null (appliedIn t) = t
  | otherwise          = polySort (renumberOne (eraseOne (dropAbs t)))

-- | `renumber` and `eraseSorts` of one sort.
renumberOne, eraseOne :: F.Sort -> F.Sort
renumberOne t = case renumber [t] of
  [t'] -> t'
  _    -> t
eraseOne t = case eraseSorts [t] of
  [t'] -> t'
  _    -> t

-- | The sort that binds the variables of `body`, numbered from 0, at the top.
polySort :: F.Sort -> F.Sort
polySort body
  | n > 0     = F.mkPoly (n - 1) body
  | otherwise = body
  where
    n = length (dedup (varsIn body))

-- | A binder of `symbolSort`'s sort with the sort as LF's Horn syntax can write it (see `erasedSort`).
erasedBind :: H.Bind a -> H.Bind a
erasedBind (H.Bind x t p a) = H.Bind x (erasedSort t) p a

hasAbs :: F.Sort -> Bool
hasAbs (F.FAbs _ _) = True
hasAbs t            = any hasAbs (children t)

-- | A sort without its `FAbs`, even those inside, each variable they bind renamed apart.
dropAbs :: F.Sort -> F.Sort
dropAbs t = fst (go Map.empty (1 + maximum (-1 : allVars t)) t)
  where
    go m n (F.FAbs i s)  = go (Map.insert i n m) (n + 1) s
    go m n (F.FVar i)    = (F.FVar (Map.findWithDefault i i m), n)
    go m n (F.FFunc a b) = two F.FFunc m n a b
    go m n (F.FApp a b)  = two F.FApp m n a b
    go _ n s             = (s, n)
    two k m n a b =
      let (a', na) = go m n a
          (b', nb) = go m na b
       in (k a' b', nb)
    allVars (F.FAbs i s) = i : allVars s
    allVars s            = varsIn s ++ concatMap allVars (children s)

eraseQual :: F.Qualifier -> F.Qualifier
eraseQual q = q { F.qParams = zipWith (\p t -> p { F.qpSort = t }) ps (eraseSorts (F.qpSort <$> ps)) }
  where
    ps = F.qParams q

eraseVar :: H.Var () -> H.Var ()
eraseVar k = k { H.hvArgs = eraseSorts (H.hvArgs k) }

eraseEqn :: F.Equation -> F.Equation
eraseEqn e = case eraseSorts (F.eqSort e : (snd <$> F.eqArgs e)) of
  t : ts -> e { F.eqSort = t, F.eqArgs = zip (fst <$> F.eqArgs e) ts }
  []     -> e

-- | The outermost applied sort variables in a sort.
appliedIn :: F.Sort -> [F.Sort]
appliedIn t
  | isApplied t = [t]
  | otherwise   = concatMap appliedIn (children t)

varsIn :: F.Sort -> [Int]
varsIn (F.FVar i) = [i]
varsIn t          = concatMap varsIn (children t)

-- | Numbers the sort variables from 0, in the order they first appear.
renumber :: [F.Sort] -> [F.Sort]
renumber ts = go <$> ts
  where
    order = zip (dedup (concatMap varsIn ts)) [0 ..]
    go (F.FVar i) = F.FVar (fromMaybe i (lookup i order))
    go t          = mapChildren go t

children :: F.Sort -> [F.Sort]
children (F.FFunc a b) = [a, b]
children (F.FAbs _ a)  = [a]
children (F.FApp a b)  = [a, b]
children _             = []

mapChildren :: (F.Sort -> F.Sort) -> F.Sort -> F.Sort
mapChildren f (F.FFunc a b) = F.FFunc (f a) (f b)
mapChildren f (F.FAbs i a)  = F.FAbs i (f a)
mapChildren f (F.FApp a b)  = F.FApp (f a) (f b)
mapChildren _ t             = t

dedup :: Eq a => [a] -> [a]
dedup = foldr (\x acc -> x : filter (/= x) acc) []

--------------------------------------------------------------------------------------------------------------------
-- Printing
--------------------------------------------------------------------------------------------------------------------

-- | Prints each item on a line, and the constraint with a line per binder and head, indented under `and` only, so
-- that a chain of binders doesn't drift right.
-- | The query's text, made as it is written: the fields are taken apart, so that what is written can go. It is the
-- query as LF's Horn syntax can write it (see `forLf`); the constraint gets those rewrites in `cstrLines`, a binder
-- and a head at a time. The kvars' declarations get the rewrites of `parseable` here, each distinct sort once.
render :: [String] -> Horn -> String
render flags h = case forLf h of
  Horn quals vars cons dis defs dat kuts cstr _ ->
    let sortTexts = Map.fromSet (oneLine . F.toHornSMT . objSorts . parseableSort)
                                (Set.fromList (concatMap H.hvArgs vars))
     in renderItems flags sortTexts quals vars cons dis defs dat kuts cstr

-- | The query but its constraint as LF's Horn syntax can write it: the applied sort variables of the constants' and
-- kvars' sorts erased (`erasedSort`, `eraseVar`), and the applied uninterpreted sorts as sort constructors
-- (`objSorts`). The kvars' sorts get `objSorts` in `render`.
forLf :: Horn -> Horn
forLf h = (objSorts h { hVars = [], hCstr = H.CAnd [], hCons = erased <$> hCons h, hDis = erased <$> hDis h })
            { hVars = eraseVar <$> hVars h, hCstr = hCstr h }
  where
    erased (x, t) = (x, erasedSort t)

renderItems :: [String] -> Map.Map F.Sort String -> [F.Qualifier] -> [H.Var ()] -> [(F.Symbol, F.Sort)]
            -> [(F.Symbol, F.Sort)] -> [F.Equation] -> [F.DataDecl] -> [F.KVar] -> H.Cstr () -> String
renderItems flags sortTexts quals vars cons dis defs dat kuts cstr =
  unlines (map oneLine before ++ (varLine sortText <$> vars) ++ map oneLine after ++ ["(constraint"]
           ++ cstrLines 1 ")" cstr)
  where
    sortText t = sortTexts Map.! t
    before = [ many [P.text "fixpoint", P.text (show f)] | f <- flags ] ++ (F.toHornSMT <$> quals)
    after = concat
      [ [ many [P.text "constant", F.toHornSMT x, F.toHornSMT t] | (x, t) <- cons ]
      , [ many [P.text "distinct", F.toHornSMT x, F.toHornSMT t] | (x, t) <- dis ]
      , F.eqnToHornSMT (P.text "define_fun") <$> defs
      , F.toHornSMT <$> dat
      , [ many [P.text "cut", F.toHornSMT k] | k <- kuts ]
      ]
    many = F.toHornMany

-- | A kvar's declaration as LF's printer writes it, with the text of its sorts given, and its name as `parseable`
-- makes it.
varLine :: (F.Sort -> String) -> H.Var () -> String
varLine sortText (H.HVar k ts n _) =
  "(var $" ++ oneLine (F.pprint (safeSymbol k)) ++ " (" ++ unwords (sortText <$> ts) ++ ")" ++ self ++ ")"
  where
    self = if n == 1 then "" else " :self " ++ show n

-- | The lines of a constraint, the last followed by the given closing parentheses: a line is written whole as it comes,
-- so the lines can be written out as they are made. Its binders and heads are written as LF's Horn syntax can write
-- them (see `forLf`).
cstrLines :: Int -> String -> H.Cstr () -> [String]
cstrLines d end (H.Head p _) = [indent d (oneLine (F.toHornSMT (objSorts p))) ++ end]
cstrLines d end (H.All b c)  =
  indent d ("(forall " ++ oneLine (F.toHornSMT (objSorts (erasedBind b)))) : cstrLines d (')' : end) c
cstrLines d end (H.CAnd [])  = [indent d "(and)" ++ end]
cstrLines d end (H.CAnd cs)  = indent d "(and" : andLines (d + 1) (')' : end) cs

andLines :: Int -> String -> [H.Cstr ()] -> [String]
andLines _ _ []         = []
andLines d end [c]      = cstrLines d end c
andLines d end (c : cs) = cstrLines d "" c ++ andLines d end cs

indent :: Int -> String -> String
indent d s = replicate d ' ' ++ s

oneLine :: P.Doc -> String
oneLine = P.renderStyle P.style { P.mode = P.OneLineMode }
