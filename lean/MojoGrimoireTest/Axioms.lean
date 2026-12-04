import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.InitAttr
import Lean.Compiler.LCNF.Util
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
The check that every declaration of `lean/` is trusted (ADR-2026-11-15-1906).
`#check_axioms` names the root modules of the libraries to check. `MojoGrimoireCheck`
imports `MojoGrimoireCheckImports`, which Lake generates with one import for
each module of the checked libraries (#525), and runs it as its last command.
It fails the build when a declaration of one of their modules, of a module
under the root of the module that runs it, or of that module itself:

* depends on an axiom other than Lean's three standard ones, `propext`,
  `Classical.choice` and `Quot.sound`. A `sorry` depends on `sorryAx`, and
  a proof by native evaluation (`native_decide`, `decide +native`, or
  `bv_decide` when it reaches its SAT step) on an axiom that its tactic
  adds, so both fail the check;
* is `unsafe` or `partial`;
* is `implemented_by` other code, or `extern`, or has an `init` attribute,
  so that a program would not run the definition that the proofs are about.
  An `init` attribute, regular or builtin, replaces a definition's value with
  the result of other code when its module is loaded (#544). An `initialize`
  block gives one: to the constant that it names, or to its code if it names
  none;
* is a definition `f._unsafe_rec` that is not `partial`. Lean compiles `f`
  from `f._unsafe_rec` whenever one exists, and makes its own only as a
  `partial` definition, for any recursion (#544). The check looks at the
  shape, not at who made it;
* uses directly `runST`, `runEST`, the token type `Void` (or
  `Void.nonemptyType`, which defines it), `Void.mk`, anything of `ST.Out` or
  `EST.Out`, or a primitive of `ST.Prim`. For code that uses one state token
  twice, the kernel takes two reads of a reference to give the same value,
  while the program reads twice and can see a change, so a proof about it
  need not hold (#544). Code that passes a token by hand must name the
  token's type somewhere: in its own binders, or in a proof from which
  `Classical.choose` draws it. So theorems follow this rule too, and a proof
  that unfolds `ST` is rejected;
* uses directly a private declaration of Lean or of a dependency that
  itself uses one of those: only `import all` reaches it, and one of them
  hands its caller's code to `runST` (#544).

There is one exception to the bans on `unsafe` and `implemented_by`. For every
inductive type `T` except one of exactly one constructor, Lean 4.36 generates
`T.ctorIdx`, which gives each constructor's index, and has it implemented by
`T.ctorIdx._impl`, an `unsafe` definition that reads the tag of the value at
run time (`Lean.mkCtorIdx`). Lean needs both: without them it cannot build
`T.noConfusion`. The check allows `T.ctorIdx` to be implemented by
`T.ctorIdx._impl`, and `T.ctorIdx._impl` to be `unsafe`, only for a type of
two or more constructors, so the pair of a type of no constructors is still
rejected, and only when the pair has exactly the shape that Lean generates
(`isGeneratedCtorIdx`); each must still pass every other test. The check looks
at the shape, not at who wrote the pair: any pair that differs from the
generated shape is rejected, and a pair in exactly that shape is accepted even
when it is written by hand, since it behaves the same.

The shape is: `T` is a safe inductive type of two or more constructors, not
in `Prop` and not one that the run time represents in its own way, declared
in the same module as the pair; `T.ctorIdx` is safe and its value is the
`casesOn` of its argument whose case for each constructor is that
constructor's index; its implementation is exactly `T.ctorIdx._impl`, of the
same type, whose value is exactly `getObjTagNat` of its last argument. The
compiled code of `T.ctorIdx` then equals its definition only if Lean's
run-time tag of a value is its constructor's index, and the check trusts
that, as it trusts the compiler. `MojoGrimoireTest.AxiomsGuard`
shows that a pair that differs from the shape is rejected.

It also fails when a source file in `lean/` is not imported, or belongs to a
library that is not checked, so that every module of `lean/` is checked; when
an imported module is under neither a checked root nor the root of a
dependency (`dependencyRoots`), or a module of a library is under no checked
root, so that a library or an executable whose sources lie outside `lean/` is
not skipped in silence; when no module under a root was checked, so that a
renamed library is not skipped in silence; and when any text follows it,
since the check would not see a command there.

The modules of the libraries are those that the modules imported by the
running module import (`libraryModules`): `MojoGrimoireCheckImports`, a
`prelude`, imports every module of every library but the check's module and
itself, and Lake fails to write it when an executable's root is not a
library's module, or is built from another file than that module's. That
catches a module of the package named after a dependency, such as
`Plausible.X`. A package that the lakefile requires is a dependency only
once its root joins `dependencyRoots`, which review of the lakefile guards.

Lean tries a command's macros before its elaborators, and the parser of
higher priority wins, so any module could stop the check from running: a
macro for `#check_axioms`, another elaborator for it, or another syntax that
starts with it (#537). The check fails when it finds one of them
(`takeovers`). It does not see a syntax that starts with a syntax category
rather than a keyword, since Lean files it under no token. A takeover that
stops the check from running is caught outside it:
the check logs a line that starts with `#check_axioms passed:` when it
passes, and `scripts/build-lean.sh` fails unless that line is in the log
that Lake keeps for `MojoGrimoireCheck` alone, so a message that another
module logs does not count. Code written to log that line while
`MojoGrimoireCheck.lean` is checked is not caught; review is the guard
against it, as against any other code that runs during the build.

The lakefile is trusted configuration, which review guards: the check
defends against Lean source, not against a change to `lakefile.lean`
(the human, 2026-12-04, #537). #548 lists the routes that a lakefile change
opens, such as a new `require`, a moved build directory or native code
linked into the executable.

The bans on `unsafe`, `partial`, `implemented_by`, `extern`, `init`, a
hand-written `_unsafe_rec`, the state primitives and private library code
keep the compiled code equal to the definitions that the proofs are about, up to
the exception above. Native evaluation is banned because it trusts that the
compiled code computes what the kernel would; the human ruled so on
2026-12-04 (#544), while nothing in `lean/` used it.

Lean does not keep an `example`, so the check cannot see one. A `sorry` in an
example gives a warning, and `lean/` builds with `lake build --wfail`, so it
fails the build (ADR-2026-11-15-1906). Native evaluation in an example proves
nothing that another declaration can use.
-/

namespace MojoGrimoireTest

open Lean Elab Command Meta

/-- Lean's three standard axioms: the only ones a declaration may use. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The type and the value that Lean generates for `T.ctorIdx`, given an
inductive type `T` of other than one constructor (`Lean.mkCtorIdx`): the
`casesOn` of the argument, whose case for each constructor is that
constructor's index as a literal. -/
def ctorIdxDecl (ind : InductiveVal) : MetaM (Expr × Expr) := do
  let us := ind.levelParams.map mkLevelParam
  let nat := mkConst ``Nat
  forallBoundedTelescope ind.type (ind.numParams + ind.numIndices) fun xs _ => do
    let params := xs.extract 0 ind.numParams
    let indices := xs.extract ind.numParams xs.size
    let indType := mkAppN (mkConst ind.name us) xs
    let type ← mkForallFVars xs (← mkArrow indType nat)
    let value ← withLocalDeclD `x indType fun x => do
      let motive ← mkLambdaFVars (indices.push x) nat
      let casesOn := mkConst (mkCasesOnName ind.name) (.one :: us)
      let mut value := mkApp (mkAppN (mkApp (mkAppN casesOn params) motive) indices) x
      for c in ind.ctors do
        let ctor ← getConstInfoCtor c
        let ctorType ← instantiateForall ctor.type params
        value := mkApp value <| ← forallBoundedTelescope ctorType ctor.numFields
          fun fields _ => mkLambdaFVars fields (mkRawNatLit ctor.cidx)
      mkLambdaFVars (xs.push x) value
    return (type, value)

/-- The value that Lean generates for `T.ctorIdx._impl`, given the type of
`T.ctorIdx`: `getObjTagNat` of its last argument. -/
def ctorIdxImplValue (type : Expr) : MetaM Expr :=
  forallTelescope type fun args _ => do
    let some x := args.back? | throwError "{type} takes no argument"
    let xType ← Meta.inferType x
    mkLambdaFVars args (mkApp2 (mkConst ``getObjTagNat [← Meta.getLevel xType]) xType x)

/-- Whether `T.ctorIdx` and `T.ctorIdx._impl` are exactly the pair that Lean
generates for the inductive type `t`. `T` is a safe inductive type with two
or more constructors, not one of the types that the run time represents in
its own way, and it eliminates into `Type`. All three are declared in the
same module. `T.ctorIdx` is safe, and its type and value are the ones that
`ctorIdxDecl` builds. It is implemented by `T.ctorIdx._impl`, which has the
same type and the value that `ctorIdxImplValue` builds. Terms are compared
up to the names and annotations of their binders. -/
def isGeneratedCtorIdx (env : Environment) (t : Name) : MetaM Bool := do
  let idx := t.str "ctorIdx"
  let impl := idx.str "_impl"
  let some (.inductInfo ind) := env.find? t | return false
  let some (.defnInfo d) := env.find? idx | return false
  let some (.defnInfo i) := env.find? impl | return false
  let sameModule := [idx, impl].all (env.getModuleIdxFor? · == env.getModuleIdxFor? t)
  unless sameModule && !ind.isUnsafe && ind.numCtors ≥ 2 do return false
  if Compiler.LCNF.isRuntimeBuiltinType t || (← Meta.isPropFormerType ind.type) then
    return false
  unless d.safety == .safe && i.safety == .unsafe do return false
  unless d.levelParams == ind.levelParams && i.levelParams == ind.levelParams do
    return false
  unless Compiler.getImplementedBy? env idx == some impl do return false
  let (type, value) ← ctorIdxDecl ind
  return d.type == type && d.value == value && i.type == type &&
    i.value == (← ctorIdxImplValue type)

/-- Whether a declaration that uses `c` could run code with a state token
used twice, which compiled code and the kernel see differently (#544): the
primitives of `ST`, the two ways to run it, the token's type under either of
its names, and the results that carry it, with their fields. Code that
passes a token by hand must name one of them, or draw it from a proof that
does. -/
def tokenEscape (c : Name) : Bool :=
  [``runST, ``runEST, ``Void, ``Void.mk, ``Void.nonemptyType].contains c ||
    [`ST.Prim, `ST.Out, `EST.Out].any (·.isPrefixOf c)

/-- The roots of the dependencies' modules that the package imports: Lean's
toolchain and Plausible (ADR-2026-11-15-1905). An import under another root
of theirs, such as `Lake`, fails the check until the root is added here. -/
def dependencyRoots : List Name := [`Init, `Std, `Lean, `Plausible]

/-- Whether `c` is a private declaration of Lean's libraries or of a
dependency that itself uses the state token or its primitives. Only
`import all` reaches one, and one of them hands its caller's code to
`runST` (#544). Lean's own code may use the others, which are safe. -/
def privateEscape (env : Environment) (c : Name) : Bool := Id.run do
  unless isPrivateName c do return false
  let some idx := env.getModuleIdxFor? c | return false
  let some mod := env.header.moduleNames[idx.toNat]? | return false
  let some info := env.find? c | return false
  return dependencyRoots.contains mod.getRoot &&
    info.getUsedConstantsAsSet.toList.any tokenEscape

/-- Why the declaration `n` is not trusted, if it is not. -/
def untrusted (env : Environment) (n : Name) (info : ConstantInfo) :
    CommandElabM (Option String) := do
  let generated (t : Name) := liftTermElabM (isGeneratedCtorIdx env t)
  if info.isUnsafe then
    let isImpl := n matches .str (.str _ "ctorIdx") "_impl"
    unless isImpl && (← generated n.getPrefix.getPrefix) do return some "is unsafe"
  -- A `partial` definition is an opaque constant whose code is its
  -- `_unsafe_rec`. Well-founded recursion makes an `_unsafe_rec` too, for
  -- the compiler, beside a definition with a value, so the copy alone is not
  -- a sign of `partial`.
  if info matches .opaqueInfo _ && env.contains (n.str "_unsafe_rec") then
    return some "is partial"
  if let some impl := Compiler.getImplementedBy? env n then
    let isIdx := n matches .str _ "ctorIdx"
    unless isIdx && impl == n.str "_impl" && (← generated n.getPrefix) do
      return some s!"is implemented by {impl}"
  if isExtern env n then return some "is extern"
  if hasInitAttr env n || isIOUnitInitFn env n then return some "has an init attribute"
  -- Lean compiles `f` from `f._unsafe_rec` whenever one exists, and makes
  -- its own only as a `partial` definition.
  if n matches .str _ "_unsafe_rec" && !(info matches .defnInfo { safety := .partial, .. }) then
    return some "is an _unsafe_rec that Lean did not make"
  -- Theorems too: `Classical.choose` can draw the token's type out of a proof.
  let used := info.getUsedConstantsAsSet.toList
  let escapes := used.filter tokenEscape
  unless escapes.isEmpty do return some s!"uses {escapes}"
  let privates := used.filter (privateEscape env)
  unless privates.isEmpty do return some s!"uses the private {privates}"
  let bad := (← liftCoreM (collectAxioms n)).filter (!standardAxioms.contains ·)
  if bad.isEmpty then return none
  return some s!"depends on the axioms {bad.toList}"

/-- The directory that holds the sources of a library whose module `mod` is in
the file `file`: the file's directory, one level up per dot in `mod`. -/
def sourceDir (file : System.FilePath) (mod : Name) : System.FilePath :=
  mod.components.foldl (fun dir _ => dir.parent.getD ".") file

/-- The modules whose sources are in `dir`: one for each `.lean` file under it,
other than `lakefile.lean` and the files under a hidden directory, such as
Lake's `.lake`. -/
def sourceModules (dir : System.FilePath) : IO (Array Name) := do
  let hidden (p : System.FilePath) := (p.fileName.getD "").startsWith "."
  let files ← dir.walkDir fun p => pure (p == dir || !hidden p)
  let depth := dir.components.length
  let mut mods := #[]
  for file in files do
    let isSource := file.fileName != some "lakefile.lean"
    unless file.extension == some "lean" && isSource do continue
    let some stem := file.fileStem | continue
    let dirs := (file.components.drop depth).dropLast
    mods := mods.push ((dirs ++ [stem]).foldl Name.str .anonymous)
  return mods

/-- `#check_axioms R₁ R₂ …` checks every declaration of the module that runs
it and of every imported module whose name starts with one of the roots `Rᵢ`
or with the root of the running module, and fails with each one that is not
trusted. It also fails when a module whose source is in the running module's
library directory is not imported or not under a root, when an imported
module is under neither a root, the running module's root nor a
dependency's, when a module of a library that its imports list is under no
root, when no module under a root was checked, when another macro, elaborator or syntax could take the
command over, and when any text follows it. When it passes, it logs a line
that starts with `#check_axioms passed:`. -/
syntax (name := checkAxioms) "#check_axioms " ident+ : command

/-- What could stop `#check_axioms` from running as written: a macro for it,
an elaborator for it other than `self`, and a second syntax that starts with
its keyword. -/
def takeovers (env : Environment) (self : Name) : List String :=
  let macros := (macroAttribute.getEntries env ``checkAxioms).map fun e =>
    s!"{e.declName} is a macro for #check_axioms"
  let elabs := (commandElabAttribute.getEntries env ``checkAxioms).filterMap fun e =>
    if e.declName == self then none else some s!"{e.declName} elaborates #check_axioms"
  let parsers := (Parser.parserExtension.getState env).categories.find? `command
    |>.bind (·.tables.leadingTable.get? (.mkSimple "#check_axioms")) |>.getD []
  let syntaxes := if parsers.length ≤ 1 then [] else
    [s!"{parsers.length} syntaxes start with #check_axioms"]
  macros ++ elabs ++ syntaxes

/-- The modules that the modules imported by the running module import. The
running module's own import of `Init`, which every module but a `prelude`
has, is left out. -/
def libraryModules (env : Environment) : Array Name := Id.run do
  let mut mods := #[]
  for imp in env.header.imports do
    if imp.module == `Init then continue
    let some idx := env.getModuleIdx? imp.module | continue
    let some data := env.header.moduleData[idx.toNat]? | continue
    mods := mods ++ data.imports.map (·.module)
  return mods

@[command_elab checkAxioms]
def elabCheckAxioms : CommandElab
  | `(#check_axioms $roots*) => do
    let env ← getEnv
    let main := env.mainModule
    let roots := roots.map (·.getId)
    let mut problems : Array String := (takeovers env decl_name%).toArray
    let mut checked : NameSet := {}
    let mut decls : Nat := 0
    let isChecked (mod : Name) := roots.contains mod.getRoot || mod.getRoot == main.getRoot
    let mut unchecked : NameSet := {}
    for mod in libraryModules env do
      unless isChecked mod || unchecked.contains mod.getRoot do
        unchecked := unchecked.insert mod.getRoot
        problems := problems.push s!"{mod} is in a library but under no checked root"
    for h : i in [0:env.header.moduleNames.size] do
      let mod := env.header.moduleNames[i]
      unless isChecked mod do
        unless dependencyRoots.contains mod.getRoot || unchecked.contains mod.getRoot do
          unchecked := unchecked.insert mod.getRoot
          problems := problems.push s!"{mod} is under no checked root and no dependency's"
        continue
      checked := checked.insert mod.getRoot
      for n in env.header.moduleData[i]!.constNames do
        let some info := env.find? n | continue
        decls := decls + 1
        if let some why ← untrusted env n info then
          problems := problems.push s!"{n}, in {mod}, {why}"
    for (n, info) in env.constants.map₂.toList do
      checked := checked.insert main.getRoot
      decls := decls + 1
      if let some why ← untrusted env n info then
        problems := problems.push s!"{n}, in {main}, {why}"
    for r in roots do
      unless checked.contains r do
        problems := problems.push s!"no module of {r} was checked"
    let dir := sourceDir ⟨← getFileName⟩ main
    for mod in ← sourceModules dir do
      if mod == main then continue
      unless env.header.moduleNames.contains mod do
        problems := problems.push s!"{mod} is not imported by {main}"
      unless roots.contains mod.getRoot do
        problems := problems.push s!"{mod} is not in a checked library"
    let src := (← getFileMap).source
    let tail := (← getRef).getTailPos?.getD 0
    let rest := String.Pos.Raw.extract src tail ⟨src.utf8ByteSize⟩
    unless rest.all Char.isWhitespace do
      problems := problems.push s!"text follows #check_axioms in {main}"
    unless problems.isEmpty do
      throwError m!"#check_axioms found {problems.size} problems:\n" ++
        "\n".intercalate problems.toList
    logInfo s!"#check_axioms passed: {decls} declarations under {checked.size} roots"
  | _ => throwUnsupportedSyntax

end MojoGrimoireTest
