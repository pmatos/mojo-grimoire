import MojoSpecSite.Sources

/-!
The check that the spec's prose documents the language, not the software
(`docs/decisions/spec.md#the-spec-documents-the-language`). The human asked
for it on 2026-12-03 as a plain search, to be refined if it gets in the
way.

It reads the prose of the document `docs/spec/MojoSpec.lean` and of each
readable document under `docs/spec/MojoSpec/`: the text after `#doc`, but
code blocks, code spans, directive lines (`:::`, `{include …}`) and
`%%%` metadata. In it, it fails on a word that names the software or the
compiler (`softwareWords`), on an issue number such as `#12`, and on an
ADR citation.

Three places may name the compiler, as the decision page says: the
introduction of `MojoSpec.lean`, before its first chapter; the chapter on
the reference version, `MojoSpec/Reference.lean`; and Appendix A, from its
heading in `MojoSpec.lean` on, with the chapters it includes from
`MojoSpec/Chapters/`. Appendix A may also link issues.

The readable documents whose prose has not yet been rewritten are listed
in `proseNotYetRewritten`; the PR that rewrites one removes it.
-/

namespace MojoSpecSite

/-- The words, in lower case, that name the software of the model or the compiler. -/
def softwareWords : Array String := #[
  "compiler", "compilers", "interpreter", "interpreters", "parser", "parsers",
  "checker", "checkers", "lexer", "lexers", "driver", "drivers",
  "elaborate", "elaborates", "elaborated", "elaboration", "elaborations",
  "elaborator"]

/--
The readable documents, relative to `docs/spec`, whose prose still names
the software, and so are not checked yet. The prose sweep of #489 removes
each one as it rewrites it; the list then goes.
-/
def proseNotYetRewritten : Array String := #[
  "MojoSpec/Check/Binary.lean", "MojoSpec/Check/Block.lean",
  "MojoSpec/Check/Change.lean", "MojoSpec/Check/Compare.lean",
  "MojoSpec/Check/Elems.lean", "MojoSpec/Check/Env.lean",
  "MojoSpec/Check/Errors.lean", "MojoSpec/Check/Exit.lean",
  "MojoSpec/Check/Expr.lean", "MojoSpec/Check/Fit.lean",
  "MojoSpec/Check/Folded.lean", "MojoSpec/Check/Instantiate.lean",
  "MojoSpec/Check/Loc.lean", "MojoSpec/Check/Logic.lean",
  "MojoSpec/Check/Methods.lean", "MojoSpec/Check/Operators.lean",
  "MojoSpec/Check/Pass.lean", "MojoSpec/Check/Program.lean",
  "MojoSpec/Check/Range.lean", "MojoSpec/Check/Ref.lean",
  "MojoSpec/Check/Resolve.lean", "MojoSpec/Check/State.lean",
  "MojoSpec/Check/Stmt.lean", "MojoSpec/Check/Subscript.lean",
  "MojoSpec/Check/Transfer.lean",
  "MojoSpec/Core/Program.lean", "MojoSpec/Core/Syntax.lean",
  "MojoSpec/Core/Types.lean",
  "MojoSpec/Elab/Elaborate.lean", "MojoSpec/Elab/Late.lean",
  "MojoSpec/Elab/Live.lean", "MojoSpec/Elab/Operands.lean",
  "MojoSpec/Elab/Operations.lean", "MojoSpec/Elab/Origins.lean",
  "MojoSpec/Elab/Strip.lean", "MojoSpec/Elab/Temps.lean",
  "MojoSpec/Interp/Args.lean", "MojoSpec/Interp/Eval.lean",
  "MojoSpec/Interp/Machine.lean", "MojoSpec/Interp/Run.lean",
  "MojoSpec/Interp/Value.lean",
  "MojoSpec/Parse/Compared.lean", "MojoSpec/Parse/Dispatch.lean",
  "MojoSpec/Parse/Expr.lean", "MojoSpec/Parse/HiddenTypes.lean",
  "MojoSpec/Parse/Infer.lean", "MojoSpec/Parse/InferExpr.lean",
  "MojoSpec/Parse/Lexer.lean", "MojoSpec/Parse/Parser.lean",
  "MojoSpec/Parse/SelfType.lean", "MojoSpec/Parse/Stmt.lean",
  "MojoSpec/Parse/Subset.lean",
  "MojoSpec/Soundness/Frame.lean", "MojoSpec/Soundness/ScalarElab.lean",
  "MojoSpec/Soundness/ScalarOperators.lean", "MojoSpec/Soundness/ScalarRead.lean",
  "MojoSpec/Soundness/Statement.lean"]

/-- The readable documents that may name the compiler, relative to `docs/spec`. -/
def proseMayNameCompiler : Array String := #["MojoSpec/Reference.lean"]

/-- `line` without its code spans, the text between backquotes. -/
def withoutCode (line : String) : String := Id.run do
  let mut out := ""
  let mut code := false
  for c in line.toList do
    if c == '`' then
      code := !code
      out := out.push ' '
    else
      out := out.push (if code then ' ' else c)
  return out

/-- The words of `text`: its runs of letters, in lower case. -/
def wordsOf (text : String) : Array String := Id.run do
  let mut out := #[]
  let mut word := ""
  for c in text.toList do
    if c.isAlpha then
      word := word.push c.toLower
    else if !word.isEmpty then
      out := out.push word
      word := ""
  return if word.isEmpty then out else out.push word

/-- Whether `text` holds `pre` followed by a digit, as in `#12` or `ADR-2026`. -/
def citesNumber (pre : String) (text : String) : Bool :=
  ((text.splitOn pre).drop 1).any fun rest => rest.toList.head?.any Char.isDigit

/-- What is wrong with one line of prose, `text`, with code spans taken out. -/
def lineProblems (text : String) : Array String :=
  let words := (wordsOf text).filter softwareWords.contains
  let words := words.foldl (fun acc w => if acc.contains w then acc else acc.push w) #[]
  words.map (s!"it names the {·}") ++
  (if citesNumber "#" text then #["it cites an issue"] else #[]) ++
  (if citesNumber "ADR-" text then #["it cites an ADR"] else #[])

/--
One message per problem in the prose of the document `file`, whose text is
`text`. With `chapters`, as for `MojoSpec.lean`, the introduction before the
first chapter and everything from the heading of Appendix A on are not
checked.
-/
def proseErrors (file text : String) (chapters : Bool := false) : Array String := Id.run do
  let lines := text.splitOn "\n"
  let mut out := #[]
  let mut started := false
  let mut checking := !chapters
  let mut fence := false
  let mut inMeta := false
  let mut n := 0
  for line in lines do
    n := n + 1
    if !started then
      if line.startsWith "#doc" then started := true
      continue
    if chapters && line.startsWith "# " then
      checking := !line.startsWith "# Appendix A"
      if !checking then break
    if line.startsWith "```" then
      fence := !fence
      continue
    if line.startsWith "%%%" then
      inMeta := !inMeta
      continue
    if fence || inMeta || !checking || line.startsWith ":::" || line.startsWith "{include" then
      continue
    for p in lineProblems (withoutCode line) do
      out := out.push s!"{file}:{n}: the spec's prose documents the language, but {p}; say it in the language's terms (docs/decisions/spec.md#the-spec-documents-the-language)"
  return out

/-- `proseErrors` for the document and its readable documents, in the repository at `root`. -/
def checkProse (root : System.FilePath) : IO (Array String) := do
  let spec := root / "docs/spec"
  let mut out := proseErrors "docs/spec/MojoSpec.lean"
    (← IO.FS.readFile (spec / "MojoSpec.lean")) (chapters := true)
  let docs ← filesUnder spec "MojoSpec" (· == "Chapters") (·.endsWith ".lean")
  for doc in docs.qsort (· < ·) do
    unless proseNotYetRewritten.contains doc || proseMayNameCompiler.contains doc ||
        doc == "MojoSpec/ReadableDocs.lean" do
      out := out ++ proseErrors s!"docs/spec/{doc}" (← IO.FS.readFile (spec / doc))
  for doc in proseNotYetRewritten do
    unless docs.contains doc do
      out := out.push s!"{doc} is in MojoSpecSite.proseNotYetRewritten, but is no readable document: remove it from the list"
  return out

end MojoSpecSite

