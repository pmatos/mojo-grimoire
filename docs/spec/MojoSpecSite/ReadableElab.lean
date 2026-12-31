import VersoManual
import MojoSpecSite.Readable
import MojoSpecSite.Fingerprint
import MojoSpecSite.Pins
import MojoSpecSite.Grammar

/-!
What keeps the readable layer from drifting from the Lean
(ADR-2026-11-15-2030). Each check fails the elaboration of the document,
and so the spec build, naming the place and what to do:

* `:::readable N₁ … Nₖ (pin := P₁) …` explains the declarations
  `N₁ … Nₖ` of one module of `lean/`. Each must exist, and the fingerprint
  of what each says must be the one that its own line of the pins block
  at the end of the document holds (`MojoSpecSite.Pins`): a change to a statement, a
  definition or a constructor fails the build until the block is read
  again and that line updated. A definition's fingerprint covers its source
  text (`MojoSpecSite.Fingerprint`). A block whose prose restates a
  definition that they merely refer to, from any module, pins it with
  `(pin := P)`; its text then counts too. One line per declaration
  means that PRs that change different declarations of one document merge
  without a conflict (ADR-2026-12-09-1922).
* A ```` ```grammar T ```` box inside a readable block shows the
  constructors of the inductive type `T`, or the fields of the structure
  `T`, which the block must explain. The boxes of a block together show
  each constructor exactly once.
* `{includeReadable "." M "Title" D (level := n)}` renders the module `M`
  as a section, with the readable blocks of the document module `D`. Every
  declaration of `M` must be explained by exactly one of them.
* `:::moduleDocs` in the document module `D` says that the `/-! -/` docs
  of `M`, which render on the same page, were read against its Lean
  (`docs/decisions/spec.md#module-docs-and-every-module`). It is there
  exactly when `M` has such docs. The pins of `M`'s declarations keep them
  read: a change to any declaration fails the build until its block, and
  these docs where they speak of it, are read again.
* The pins block that ends `D` pins only declarations that its blocks
  name or pin.
-/

open Lean Elab Term
open Verso ArgParse Doc Elab
open Verso.Doc.Concrete Verso.Parser
open Verso.Genre Manual
open PartElabM

namespace MojoSpecSite

/--
The readable blocks of every document module: the document module, the
module of `lean/` its declarations are from, and the declarations.
-/
initialize readableExt :
    SimplePersistentEnvExtension (Name × Name × Array Name) (Array (Name × Name × Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/--
The readable blocks of the document being elaborated that its pins block,
at its end, has yet to check: each block's directive and the declarations
it names or pins.
-/
initialize pendingExt : EnvExtension (Array (Syntax × Array Name)) ←
  registerEnvExtension (pure #[])

/-- Whether the document being elaborated has had its pins block. -/
initialize pinsSeenExt : EnvExtension Bool ←
  registerEnvExtension (pure false)

/-- The document modules that end in a pins block. -/
initialize pinsBlockExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/--
The constructors that the grammar boxes of the readable block being
elaborated show, by type. None outside a readable block.
-/
initialize grammarExt : EnvExtension (Option (Array (Name × Array String))) ←
  registerEnvExtension (pure none)

/-- The document modules that say the module docs of their Lean module were read. -/
initialize moduleDocsExt :
    SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
  }

/-- The module that declares `n`, if it is imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- The constructors of the inductive type `t`, or the fields of the structure `t`, by short name. -/
def alternatives (env : Environment) (t : Name) : Option (Array String) :=
  if isStructure env t then
    some <| (getStructureFields env t).map (·.toString)
  else match env.find? t with
    | some (.inductInfo v) => some <| v.ctors.toArray.map fun c => (c.replacePrefix t .anonymous).toString
    | _ => none

structure ReadableConfig where
  names : List (ArgParse.WithSyntax Name)
  pins : List (ArgParse.WithSyntax Name)

section
variable [Monad m] [MonadInfoTree m] [MonadLiftT CoreM m] [MonadEnv m] [MonadError m]

instance : FromArgs ReadableConfig m where
  fromArgs := ReadableConfig.mk <$> .many (.positional `name (ValDesc.name.withSyntax))
    <*> .many (.named `pin (ValDesc.name.withSyntax) false)

structure GrammarConfig where
  type : ArgParse.WithSyntax Name

instance : FromArgs GrammarConfig m where
  fromArgs := GrammarConfig.mk <$> .positional `type (ValDesc.name.withSyntax)

end

/--
The signatures of `names`, to show in a message: for an inductive type,
also each constructor's, and for a structure, each field default.
-/
def signatures (names : Array Name) : MetaM MessageData := do
  let env ← getEnv
  let mut out := m!""
  for n in names do
    out := out ++ m!"\n  {(← PrettyPrinter.ppSignature n).fmt}"
    if let some (.inductInfo v) := env.find? n then
      for c in v.ctors do
        out := out ++ m!"\n    | {(← PrettyPrinter.ppSignature c).fmt}"
    if isStructure env n then
      for f in getStructureFields env n do
        if let some (.defnInfo d) := env.find? (n ++ f ++ `_default) then
          out := out ++ m!"\n    {f} := {← Meta.ppExpr d.value}"
  return out

/-- Checks that the grammar boxes `boxes` of a readable block for `names` show each constructor once. -/
def checkGrammars (names : Array Name) (boxes : Array (Name × Array String)) : DocElabM Unit := do
  let env ← getEnv
  let types := boxes.foldl (fun ts (t, _) => if ts.contains t then ts else ts.push t) #[]
  for t in types do
    unless names.contains t do
      throwError "a grammar box shows {t}, which this readable block does not name, so its fingerprint would not cover it"
    let some alts := alternatives env t
      | throwError "a grammar box shows {t}, which is not an inductive type or a structure"
    let shown := boxes.filter (·.1 == t) |>.flatMap (·.2)
    for tag in shown do
      unless alts.contains tag do
        throwError "a grammar box of {t} shows '{tag}', which is not one of its constructors or fields: {alts.toList}"
      if (shown.filter (· == tag)).size > 1 then
        throwError "the grammar boxes of {t} show '{tag}' more than once"
    let missing := alts.filter (!shown.contains ·)
    unless missing.isEmpty do
      throwError "the grammar boxes of {t} do not show {missing.toList}; each constructor needs an alternative"

/--
A readable block: prose for a newcomer that explains the Lean declarations
it names, pinned to their fingerprint.
-/
@[directive]
def readable : DirectiveExpanderOf ReadableConfig
  | config, contents => do
    let env ← getEnv
    let names := config.names.toArray.map (·.val)
    if names.isEmpty then
      throwError "a readable block names the Lean declarations it explains"
    let mut mod? : Option Name := none
    for n in config.names do
      unless env.contains n.val do
        throwErrorAt n.syntax "{n.val} is not a Lean declaration: it may have been renamed or removed in lean/. Read the block again against the Lean and name each declaration in full, such as MojoGrimoire.HasPath.bind"
      let m := moduleOf? env n.val
      if mod?.isSome && m != mod? then
        throwErrorAt n.syntax "{n.val} is from {m}, but the block's first declaration is from {mod?}; a readable block explains declarations of one module"
      mod? := m
    let some mod := mod?
      | throwError "{names} are not from an imported module of lean/"
    let pins := config.pins.toArray.map (·.val)
    for p in config.pins do
      unless env.contains p.val do
        throwErrorAt p.syntax "{p.val} is not a Lean declaration: it may have been renamed or removed in lean/. Read the block again against the Lean and pin each definition in full, such as MojoGrimoire.HasPath"
      if names.contains p.val || (pins.filter (· == p.val)).size > 1 then
        throwErrorAt p.syntax "{p.val} is already covered by this block; name or pin each declaration once"
    if pinsSeenExt.getState (← getEnv) then
      throwError "a readable block comes before the document's pins block, which ends the document"
    modifyEnv (pendingExt.modifyState · (·.push (← getRef, names ++ pins)))
    modifyEnv (grammarExt.setState · (some #[]))
    let (blocks, boxes) ← try
        let blocks ← contents.mapM elabBlock
        pure (blocks, (grammarExt.getState (← getEnv)).getD #[])
      finally
        modifyEnv (grammarExt.setState · none)
    checkGrammars names boxes
    modifyEnv (readableExt.addEntry · (← getMainModule, mod, names))
    ``(Verso.Doc.Block.other (MojoSpecSite.Block.readable $(quote names)) #[$blocks,*])

/--
`:::moduleDocs`: the module docs of the Lean module that this document
explains were read against its Lean. It shows nothing. The pins of the
declarations (`pins`) keep them read: a change to a declaration fails
the build until its block, and these docs, are read again. The check that
the directive is there exactly when the module has docs is made when the
section is included.
-/
@[directive]
def moduleDocs : DirectiveExpanderOf Unit
  | (), contents => do
    unless contents.isEmpty do
      throwError "a moduleDocs directive holds no text; the module docs are in the Lean module"
    modifyEnv (moduleDocsExt.addEntry · (← getMainModule))
    ``(Verso.Doc.Block.concat #[])

/-- A grammar box, in the notation of `MojoSpecSite.Grammar`, inside a readable block. -/
@[code_block]
def grammar : CodeBlockExpanderOf GrammarConfig
  | config, str => do
    let some boxes := grammarExt.getState (← getEnv)
      | throwError "a grammar box belongs inside the readable block that explains {config.type.val}"
    let g ← match parseGrammar str.getVersoCodeBlock with
      | .ok g => pure g
      | .error e => throwErrorAt str e
    modifyEnv (grammarExt.setState · (some (boxes.push (config.type.val, g.lines.flatMap (·.tags)))))
    ``(Verso.Doc.Block.other MojoSpecSite.Block.grammar
        #[Verso.Doc.Block.para #[Verso.Doc.Inline.math Lean.Doc.MathMode.display $(quote g.toLatex)]])

/--
The pins block that ends a readable document (`MojoSpecSite.Pins`): checks
each declaration that its readable blocks name or pin against its line, and
that no line pins a declaration that none of them does. Logged, not thrown,
so that one build reports every stale pin. It shows nothing.
-/
@[code_block]
def pins : CodeBlockExpanderOf Unit
  | (), str => do
    if pinsSeenExt.getState (← getEnv) then
      throwError "a readable document has one pins block, at its end"
    let pinned ← match parsePins str.getVersoCodeBlock with
      | .ok p => pure p
      | .error e => throwErrorAt str "the pins block: {e}"
    let env ← getEnv
    let pending := pendingExt.getState env
    for (ref, names) in pending do
      let mut lines := #[]
      for n in names do
        let now := (← fingerprint n).getD ""
        unless pinned.any (· == (n, now)) do
          lines := lines.push (pinLine n now)
      unless lines.isEmpty do
        let set := "\n".intercalate (lines.map ("  " ++ ·)).toList
        logErrorAt ref m!"the Lean that this readable block explains has changed, or is not pinned yet. Read the block again against the Lean, and the /-! -/ docs of its module if they speak of it, correct them, then set these lines of the pins block at the end of the document, each with a blank line around it:\n{set}{← signatures names}"
    let named := pending.flatMap (·.2)
    let extra := pinned.filter (!named.contains ·.1) |>.map (·.1)
    unless extra.isEmpty do
      logErrorAt str m!"the pins block pins {extra.toList}, which no readable block of this document names or pins; remove their lines"
    modifyEnv (pendingExt.setState · #[])
    modifyEnv (pinsSeenExt.setState · true)
    modifyEnv (pinsBlockExt.addEntry · (← getMainModule))
    ``(Verso.Doc.Block.concat #[])

/--
Checks that the readable blocks of the document module `doc` explain every
declaration of the Lean module `lit`, each once.
-/
def checkCoverage (lit : VersoLiterate.LitMod) (doc : Name) : TermElabM Unit := do
  let entries := (readableExt.getState (← getEnv)).filter (·.1 == doc)
  if entries.isEmpty then
    throwError "{doc} has no readable blocks; is it imported?"
  for (_, mod, names) in entries do
    unless mod == lit.name do
      throwError "{doc} has a readable block for {names}, from {mod}, not from {lit.name}"
  let items := lit.contents.filter (!·.defines.isEmpty)
  let principal (defines : Array Name) : Name :=
    defines.foldl (fun a b => if b.toString.length < a.toString.length then b else a) defines[0]!
  let mut missing := #[]
  for item in items do
    let owners := entries.filter fun (_, _, names) => names.any item.defines.contains
    if owners.isEmpty then missing := missing.push (principal item.defines)
    if owners.size > 1 then
      throwError "{principal item.defines} is explained by more than one readable block of {doc}"
  unless missing.isEmpty do
    throwError "{lit.name}: no readable block of {doc} explains {missing.toList}. Add a readable block for each, or name it in one that explains it with its neighbours."
  for (_, _, names) in entries do
    for n in names do
      unless items.any (·.defines.contains n) do
        throwError "{doc} explains {n}, which {lit.name} does not show as a declaration"

/-- Whether the Lean module `lit` has `/-! -/` docs. -/
def hasModuleDocs (lit : VersoLiterate.LitMod) : Bool :=
  lit.contents.any fun item => item.code.any fun
    | .modDoc _ | .markdownModDoc _ => true
    | _ => false

/--
Checks that the document module `doc` says that the module docs of `lit`
were read exactly when `lit` has module docs, and that it ends in a pins
block. Logged, not thrown, so that one
build reports every problem.
-/
def checkModuleDocs (lit : VersoLiterate.LitMod) (doc : Name) : TermElabM Unit := do
  let env ← getEnv
  let marks := (moduleDocsExt.getState env).filter (· == doc)
  if marks.size > 1 then
    logError m!"{doc} says more than once that the module docs of {lit.name} were read; keep one moduleDocs directive"
  if hasModuleDocs lit then
    if marks.isEmpty then
      logError m!"{lit.name}: {doc} does not say that its module docs were read. Read the /-! -/ docs of the module against the Lean, correct them, then add to {doc} the directive :::moduleDocs, closed by :::"
  else unless marks.isEmpty do
    logError m!"{doc} says the module docs of {lit.name} were read, but it has none; remove its moduleDocs directive"
  unless (pinsBlockExt.getState env).contains doc do
    logError m!"{doc} does not end in a pins block. Add one, a code block ```pins … ```, build, and set the lines that the build prints after reading each block against the Lean"

/--
The literate JSON of the Lean module `mod`, for the document package at
`path`. Lake writes it before it builds a chapter (`needs` in the
lakefile), so this only reads the file. Verso's `loadModuleJson` starts
Lake again for each module, one after the other within a chapter.
-/
def literateJson (path : StrLit) (mod : Ident) : TermElabM String := do
  let dir : System.FilePath := path.getString
  let file := Lean.modToFilePath (dir / ".lake" / "build" / "literate") mod.getId "json"
  unless ← file.pathExists do
    throwErrorAt mod "{mod.getId} has no literate JSON at {file}: it is not a module of lean/MojoGrimoire, or this does not run in docs/spec/"
  IO.FS.readFile file

/-- The `VersoDoc` of the Lean module `mod` as a readable section, with the blocks of `doc`. -/
def readableModule (path : StrLit) (mod : Ident) (title : StrLit) (doc : Ident) : TermElabM Name := do
  let titleParts ← stringToInlines title
  let titleString := inlinesToString (← getEnv) titleParts
  let titleSyntax := .node .none nullKind titleParts
  let initState : PartElabM.State := .init titleSyntax titleSyntax
  let ctx := {
    (← DocElabContext.fromGenreTerm (mkIdent ``Manual) (← currentDocName)) with
    docReconstructionPlaceholder := none
  }
  let g := ctx.genre
  let (titleTerm, _) ← DocElabM.run ctx {} initState <| do
    titleParts.mapM (elabInline ⟨·⟩)
  let modJson ← literateJson path mod
  let lit ← match VersoLiterate.loadJsonString modJson s!"JSON for {mod.getId}" with
    | .ok lit => pure lit
    | .error e => throwErrorAt mod e
  withRef doc <| checkCoverage lit doc.getId
  withRef doc <| checkModuleDocs lit doc.getId
  let docConst := docName doc.getId
  unless (← getEnv).contains docConst do
    throwErrorAt doc "{doc.getId} is not an imported Verso document"
  let jsonName ← mkFreshUserName (mod.getId ++ `readableJson)
  addAndCompile <| .defnDecl {
    name := jsonName, levelParams := [], type := mkConst ``String, value := mkStrLit modJson,
    hints := .regular 0, safety := .safe
  }
  let name ← mkFreshUserName (mod.getId ++ `readablePart)
  let title ← titleTerm.mapM (elabTerm · (some (.app (mkConst ``Verso.Doc.Inline) g)))
  let title ← Meta.mkArrayLit (.app (mkConst ``Verso.Doc.Inline) g) title.toList
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars <|
    mkAppN (mkConst ``readablePage!) #[mkConst jsonName, title, mkStrLit titleString, mkConst docConst]
  if value.hasMVar then
    throwError "the title of {mod.getId} did not elaborate"
  withOptions (Compiler.LCNF.compiler.extract_closed.set · false) do
    addAndCompile <| .defnDecl {
      name, levelParams := [], type := .app (mkConst ``Verso.Doc.VersoDoc) g,
      value,
      hints := .regular 0, safety := .safe
    }
  return name

structure IncludeReadableConfig where
  path : StrLit
  level : NumLit
  modName : Ident
  title : StrLit
  doc : Ident

section
variable [Monad m] [MonadError m] [MonadLiftT CoreM m]

instance : FromArgs IncludeReadableConfig m where
  fromArgs := IncludeReadableConfig.mk <$> .positional' `path <*> .named' `level false
    <*> .positional' `name <*> .positional' `title <*> .positional' `doc

end

/--
`{includeReadable "." M "Title" D (level := n)}`: the Lean module `M` as a
section at level `n`, each declaration shown by its readable block from the
document module `D` with its Lean hidden under it.
-/
@[part_command Lean.Doc.Parser.Block.command]
def includeReadable : PartCommand
  | .command v => do
    unless v.name.getId == `includeReadable do throwUnsupportedSyntax
    let {path, level, modName, title, doc} ← parseThe IncludeReadableConfig (← parseArgs v.args)
    let name ← readableModule path modName title doc
    closePartsUntil level.getNat (← getRef).getHeadInfo.getPos!
    addPart <| .included (mkIdentFrom modName name)
  | _ => throwUnsupportedSyntax

end MojoSpecSite
