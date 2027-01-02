import MojoGrimoire.Check.TraitDecls
import MojoGrimoire.Check.Shape
import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.Decorators
import MojoGrimoire.Check.ListedOperators

/-!
The checks of declarations that the compiler makes as it resolves them,
before any body: names that must be distinct, a function's signature, and
a struct's fields and initializers, among them two initializers of one
signature (#419), in the order Mojo checks them (#882).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Rejects a list of names that holds a name twice. -/
def checkDistinct : List Name → Except CheckError Unit
  | [] => pure ()
  | x :: xs => if xs.contains x then throw (.duplicate x) else checkDistinct xs

/-- Checks that no struct of the program `prog` has the name of another one or
of a function, and that no declaration is named `std`, the name of the
standard library in every file (#1597). -/
def checkFileNames (prog : Program) : Except CheckError Unit := do
  let structs := prog.structs.map (·.name)
  checkDistinct structs
  if let some s := structs.find? fun s => (findFun prog s).isSome then throw (.duplicate s)
  if structs.contains "std" || (findFun prog "std").isSome then throw (.duplicate "std")

/-- Rejects a struct `sd` with two fields of one name, or with a method, an
initializer or a destructor named as one of its fields, `duplicate`, the first of
the fields and then of the methods in their order. -/
def checkFieldNames (sd : StructDecl) : Except CheckError Unit := do
  checkDistinct (sd.fields.map (·.1))
  for fd in sd.methods do
    if (fieldTy sd fd.name).isSome then throw (.duplicate fd.name)
  if sd.init.isSome && (fieldTy sd "__init__").isSome then throw (.duplicate "__init__")
  if sd.deinitDecls.any (·.name == "__deinit__") && (fieldTy sd "__deinit__").isSome then throw (.duplicate "__deinit__")

/-- Checks the signature of the function `fd`: its parameters have distinct
names and declarable types, and its result is declarable or `None`. What a
type of the library declares may have a function with a `ref` parameter in
its place (`held`, #934). The compiler resolves `main`'s signature so before it checks its shape. -/
def checkSignature (prog : Program) (fd : FunDecl) (held := false) : Except CheckError Unit := do
  checkDistinct (fd.params.map (·.name))
  for prm in fd.params do
    unless validParam prog prm held || onlyUnproven prog prm.ty do throw (typeError prog prm.ty)
  if let some t := invalidError? prog fd then throw (typeError prog t)
  unless validResult prog fd held || onlyUnproven prog fd.result do throw (typeError prog fd.result)
  if leavesOrigin fd.result then throw (.invalidType fd.result)
  if let some e := signatureOriginError prog fd then throw e
  unless held do provenTypes prog (fd.params.map (·.ty) ++ [fd.result])

/-- The kind of the convention `c` that tells two declarations of one name
apart: the compiler takes `imm` and `mut` as one, and `var` and `deinit` as
one. -/
def overloadKind : Conv → Conv
  | .mutable => .read
  | .deinit => .owned
  | c => c

/-- What tells the initializer `fd` of the struct `s`, which `n` others
precede, from another of its struct: the type and the kind of the
convention of each of its parameters but the `out` ones, which are its
result, the name of each that only its name gives an argument
(#1740), and which takes any number of them (#1917). -/
def initSignature (prog : Program) (s : Name) (n : Nat) (fd : FunDecl) :
    List (Ty × Conv × Option Name) :=
  let m := methodMarkers prog s (overloadName "__init__" n)
  (fd.params.zipIdx.filter (·.1.conv != .out)).map fun (p, i) =>
    (p.ty, overloadKind p.conv, if m.keywordOnly i then some p.name else if isPack p.name then some "*" else (keywordsOf? p.name).map fun _ => keywordsMark)

/-- Checks `@explicit_destroy` on the struct or trait `sd`: it takes one text,
and a struct that has it opts out of `Deinitable`, with no message of its own
(#2051). -/
def checkExplicitDestroy (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  for d in decoratorsOf prog sd.name do
    if d.name == "explicit_destroy" then
      let own := sd.conformances.find? (optedOut · == some "Deinitable")
      unless (d.args matches some [.text _]) && (sd.trait || own.any (!entryMessage ·)) do
        throw (.invalidDecorator d.name)

/-- Whether the list of the struct `sd` disagrees with itself (#2051): it opts
out of a trait twice, or out of one that it names or that a trait it names
inherits. -/
def listsClash (prog : Program) (sd : StructDecl) : Bool :=
  let out := sd.conformances.filterMap optedOut
  let given := boundNames prog (prog.structs.length + 1) (sd.conformances.filter (optedOut · == none))
  let given := given ++ given.flatMap preludeParents
  out.any fun k => out.count k > 1 || given.contains k

/-- Whether the struct `s` names itself in its list of traits, or a struct whose
list leads back to it, in at most `n` steps. -/
def listsItself (prog : Program) (s : Name) : Nat → Name → Bool
  | 0, _ => false
  | n + 1, c => c == s || (findStruct prog c).any fun sd =>
    !sd.trait && sd.conformances.any fun c => listsItself prog s n (entryTrait c)

/-- The error of the entry `c` of the list of traits of the struct `s`, when it is a
value or a type with arguments (`spelledName`, #1596): a name of nothing in it
is unknown, a value is no type, a trait takes no arguments and neither does a
type without parameters, and a generic type is no trait, with its arguments or
without them, when it is not concrete. One with an operator is as `operatorError?` says. -/
def listedError? (prog : Program) (s c : Name) : Option CheckError :=
  let unknown (xs : List Name) := (xs.find? (nameKind prog · == .unknown)).map CheckError.unknownVariable
  if let some (xs, text) := spelled? valueMark c then
    some ((unknown xs).getD (.valueAsType text)) else
  match spelled? listedTypeMark c with
  | some ([x], "") => some (.invalidType (.struct x))
  | some ([], text) => some (.valueAsType text)
  | some (x :: xs, text) => match nameKind prog x with
    | .trait => some (.notAList (.struct x))
    | .function => some (.arityMismatch x 0 1)
    | _ => if x == s then some (.recursiveStruct s) else (unknown (x :: xs)).getD (.traitConformance s text)
  | _ => operatorError? prog s c

/-- Rejects the struct `sd` when one of its conformances is not a trait of
the standard library's prelude (`preludeTraits`) or of the program
(`nameKind`). A generic type whose parameters are not given is `invalidType`,
and the struct itself, or one that names it there, needs itself
(`recursiveStruct`). Any other type, a struct of the program or of the prelude,
`Int` among them, is `traitConformance`, since only traits can be
conformed to (#1333, #1596), a function or another value is the error
it is in any type place (`nameError`), and a name of nothing the
compiler's "use of unknown declaration", `unknownVariable`, at the
struct's declaration (#435). A trait's conformances are the traits it
inherits, under the same rule. The bounds of a type parameter are its
archetype's conformances: a type there is a value where a trait is
expected, `valueAsType`.

An entry that no list may hold comes before all of these, as does `not` in a
trait's list, both `traitConformance` (#2051). -/
def checkTraitNames (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  if let some c := sd.conformances.find? fun c => malformedEntry c || (sd.trait && (optedOut c).isSome) then
    throw (.traitConformance sd.name (entryTrait c))
  for (e, i) in sd.conformances.zipIdx do
    let c := entryTrait e
    (listedError? prog sd.name c).forM throw
    match nameKind prog c with
    | .trait => pure ()
    | .type | .generic =>
      if sd.archetype then throw <| match sd.conformances.take i with
        -- `P & Int` asks the combination of the traits before it for an operator.
        | [] => .valueAsType c
        | ks => .missingMethod (.struct s!"AnyTrait[{" & ".intercalate ks}]") "__and__"
      if listsItself prog sd.name (prog.structs.length + 1) c then throw (.recursiveStruct sd.name)
      if nameKind prog c == .generic || prog.generics.any (·.1 == c) then throw (.invalidType (.struct c))
      throw (.traitConformance sd.name c)
    -- A type of the library may have a trait that the program does not import.
    | _ => unless isAppliedName sd.name do throw ((nameError prog false c).getD (.unknownVariable c))

/-- Checks the list of traits of the struct or trait `sd`: a trait does not
inherit itself, `@explicit_destroy` stands where it may
(`checkExplicitDestroy`), each entry names a trait (`checkTraitNames`), and the
list does not disagree with itself (`listsClash`), which is `traitConformance`. -/
def checkConformances (prog : Program) (sd : StructDecl) : Except CheckError Unit := do
  if sd.trait && (conformedTraits prog sd).any (·.name == sd.name) then throw (.recursiveStruct sd.name)
  checkExplicitDestroy prog sd
  checkTraitNames prog sd
  if listsClash prog sd then throw (.traitConformance sd.name "not")

/-- The struct that the elements of a list or an array of type `t`, or of one
that a pointer points to, lead to, under any number of lists and arrays; none
for any other type. -/
def containerStruct : Ty → Option Name
  | .list u | .array u _ => match elemBase u with
    | .struct v => some v
    | _ => none
  | .listIter u (.pointer ..) => containerStruct u
  | _ => none

/-- Whether `t` is a list or an array whose elements are lists or arrays
too. -/
def nestedContainer : Ty → Bool
  | .list (.list _) | .list (.array _ _) | .array (.list _) _ | .array (.array _ _) _ => true
  | _ => false

/-- The struct whose declaration the parameter `q` resolves at its
function's or initializer's place: a list or an array of a struct, under any number of lists
and arrays, resolves that struct (`containerStruct`). A `mut`, `var` or
`ref` parameter resolves it only through a list or an array of lists or
arrays (`nestedContainer`): `mut x: List[Pair]` resolves nothing, and
`mut x: List[List[Pair]]` resolves `Pair`, as Mojo does (#359, #769). -/
def paramStruct (q : Param) : Option Name :=
  match q.conv with
  | .mutable | .owned | .ref => if nestedContainer q.ty then containerStruct q.ty else none
  | _ => containerStruct q.ty

/-- The declarations reached by initializer parameters, in order, up to
the first local error of the declaration, if any. Their resolution can
itself report an earlier error (#769). -/
structure DeclChecks where
  reached : List Name := []
  result : Except CheckError Unit := .ok ()

/-- Each parameter has a declarable type, and one passed `deinit` the
struct's (`memberParam`), as in the move initializer and the
initializers of `dn_*_init` (#658, #1594). It resolves the struct it reaches before its name is checked
against the earlier ones and before any later parameter (#882, #769). -/
def initParams (prog : Program) (s fn : Name) : List Name → List Param → DeclChecks
  | _, [] => {}
  | seen, q :: qs =>
    match memberParam prog s fn q with
    | .error e => { result := .error e }
    | .ok () =>
      let rest : DeclChecks := if seen.contains q.name then { result := .error (.duplicate q.name) }
        else initParams prog s fn (q.name :: seen) qs
      match paramStruct q with
      | none => rest
      | some v => { rest with reached := v :: rest.reached }

/-- Checks the initializers `fds` of the struct `s`, in the order they are
declared, each whole before the next: its receiver and result
(`initReceiver`), at most one `out` parameter, its parameters
(`initParams`), and then that its signature repeats none of the earlier
ones, `sigs` (`initSignature`), which Mojo rejects as a redefinition,
`duplicate`, at the second, whatever the results and the names of the
parameters that take positional arguments (#419). The earlier ones passed every check, so a repeat is of two
initializers that Mojo accepts alone (#882). One of an extension repeats only those of the same extension
(#2503). -/
def checkInits (prog : Program) (s : Name) : List (List (Ty × Conv × Option Name)) →
    List FunDecl → DeclChecks
  | _, [] => {}
  | sigs, fd :: fds =>
    match initReceiver s fd *> checkOuts fd.name fd.params.tail with
    | .error e => { result := .error e }
    | .ok () =>
      let params := initParams prog s fd.name [] fd.params
      match params.result *> (if isAppliedName s then pure () else provenTypes prog (fd.params.map (·.ty))) with
      | .error e => { params with result := .error e }
      | .ok () =>
        let sig := initSignature prog s sigs.length fd
        let origin (i : Nat) := prog.extensionOf (overloadName (s ++ "." ++ fd.name) i)
        if sigs.reverse.zipIdx.any fun (earlier, i) => earlier == sig && origin i == origin sigs.length then
          { params with result := .error (.duplicate "__init__") }
        else match allDecorators prog .method (overloadName (s ++ "." ++ fd.name) sigs.length) with
        | .error e => { params with result := .error e }
        | .ok () =>
          let rest := checkInits prog s (sig :: sigs) fds
          { rest with reached := params.reached ++ rest.reached }

/-- Checks the initializers of the struct `sd`, the replaced ones and the
last, in the order they are declared (`checkInits`). The destructor
declarations, which the parser keeps beside them for their shapes, are not
initializers and are checked by `checkDeinitDecls`. The initializers that copy and move
a value have their decorators checked last. -/
def checkInitDecls (prog : Program) (sd : StructDecl) : DeclChecks :=
  let inits := checkInits prog sd.name [] ((sd.replacedInits ++ sd.init.toList).filter fun fd =>
    fd.name != "__deinit__" && fd.name != "__del__")
  { inits with result := inits.result *> sd.methods.forM fun fd =>
      if fd.name == copyInitName || fd.name == moveInitName then
        allDecorators prog .method (sd.name ++ "." ++ fd.name)
      else pure () }

/-- Rejects a struct that declares the method `__del__` twice,
`duplicate`. -/
def checkDelCount (sd : StructDecl) : Except CheckError Unit :=
  if (sd.methods.filter (·.name == "__del__")).length > 1 then throw (.duplicate "__del__")
  else pure ()

/-- Checks the declaration of the struct `sd`, as the compiler does when it
resolves it, in its order: its fields have distinct names and no method
has the name of a field, its destructor has the shape of a destructor and
it declares no `__del__` twice (`checkDelCount`), and its initializers are
checked (`checkInitDecls`). Its field types come after them
(`checkFieldTypes`): so a repeated parameter of an initializer comes
before an unknown field type, wherever the field stands (#882), and a
destructor's shape before both (#364). Two methods of one name are not
checked here: `checkStruct` checks them with the struct's members. -/
def checkFieldDecls (prog : Program) (sd : StructDecl) : DeclChecks :=
  match checkFieldNames sd *> checkDeinitDecls prog sd.name sd.deinitDecls *> checkDelCount sd with
  | .error e => { result := .error e }
  | .ok () => checkInitDecls prog sd

/-- Rejects a struct whose values a trait gives the method `copy` and that
has a field named `copy`: the compiler reports "invalid redefinition of
'copy'" where it resolves the struct, whether or not a value copies
anything. `Copyable`, `ImplicitlyCopyable` and `TrivialRegisterPassable`
give it, and `Movable` alone does not: a field named `copy` of such a
struct is the field that `p.copy()` calls, and has no `__call__` (#429). -/
def checkCopyField (sd : StructDecl) : Except CheckError Unit :=
  if sd.copying != .none && (fieldTy sd "copy").isSome then throw (.duplicate "copy")
  else pure ()

end MojoGrimoire.Check
