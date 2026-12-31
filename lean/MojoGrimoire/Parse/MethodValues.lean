import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.PointerConvert
import MojoGrimoire.Core.Library
import MojoGrimoire.Parse.CallNames

/-!
Methods by their names (#2051).

`S.m`, written with no call, is the method `m` of the struct `S` as a value: a
function whose first parameter is the receiver, so that `xs^.deinit_with(S.m)`
hands each element to it. A function that calls the method stands for it.

`__deinit__` can be named too, in `x^.__deinit__()` or `S.__deinit__(x^)`: a
struct that is `Deinitable`, or that declares it, has a method of that name,
which destroys its receiver as the end of its life does.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of the function that stands for the method `m` of the struct
`s`. -/
def methodValueName (s m : Name) : Name := appliedName methodValueMark [s, m]

/-- The function `f` that calls the method `fd` of the struct `s`: it takes the receiver and the
arguments as the method does, whose markers are `marks`, and gives its result. -/
def methodCaller (s f : Name) (fd : FunDecl) (marks : Markers := {}) : FunDecl :=
  let m := fd.name
  let own (x : Name) : Name := if x == "self" then "$self" else x
  let named (p : Param) : Param := { p with name := own p.name, conv := if p.conv == .deinit then .owned else p.conv }
  let ps := fd.params.map named
  -- What the result borrows from the receiver goes with its name.
  let given (k : PointerKind) : PointerOrigin → PointerKind × PointerOrigin
    | .parts ps => (k, .parts (ps.map fun p => { p with root := own p.root }))
    | o => (k, o)
  let give (p : Param) : Expr :=
    let e := if p.conv == .owned then .transfer (.var p.name) else .place (.var p.name)
    if (fd.params.findIdx? (·.name == p.name)).any marks.keywordOnly then keywordArg p.name e else e
  let call : Expr := match fd.params, ps with
    | p :: _, q :: qs =>
      if p.name != "self" then .call (methodCallee s m) (ps.map give)
      else .method (if q.conv == .owned then .transferred (.var q.name) else .var q.name) m (qs.map give)
    | _, _ => .call (methodCallee s m) []
  { name := f, params := ps, result := mapOrigins given fd.result, raises := fd.raises
    origin := fd.origin.map (·.map fun o => { o with root := own o.root })
    body := if fd.result == .noneType then [.expr call] else [.ret (some call)] }

/-- The function that stands for the method `copy` that the struct `s` has without declaring it. -/
def givenCopy (s : Name) : FunDecl :=
  { name := methodValueName s "copy", params := [⟨.read, "$self", .struct s⟩], result := .struct s
    body := [.ret (some (.copy (.var "$self")))] }

/-- The function that stands for the method `m` of the struct `s`, when the
struct declares one of that name (`methodCaller`), or has a `copy` that it does not declare (`givenCopy`). One that returns a reference
(`withNamedMethods`), or names a type that the program does not have, has none. -/
def methodValue (prog : Program) (s m : Name) : Option FunDecl := do
  let sd ← findStruct prog s
  guard (!sd.trait)
  let fds := sd.methods.filter (·.name == m)
  if fds.isEmpty && m == "copy" && sd.copying != .none && !isLibraryDType sd then return givenCopy s
  let [fd] := fds | none
  guard (fd.origin.isNone && fd.params.all (declarableTy prog ·.ty) && declarableTy prog fd.result)
  pure (methodCaller s (methodValueName s m) fd ((prog.markers.lookup (methodCallee s m)).getD {}))

/-- The function named `f` that stands for a method, if it is one
(`methodValue`). -/
def methodValueDecl? (prog : Program) (f : Name) : Option FunDecl :=
  if !f.startsWith methodValueMark then none else
  prog.structs.findSome? fun sd =>
    if methodValueName sd.name "copy" == f then methodValue prog sd.name "copy" else sd.methods.findSome? fun fd =>
      if methodValueName sd.name fd.name == f then methodValue prog sd.name fd.name else none

/-- The place `p` as a value, when it is the name of a method after that of a
struct, which no variable in scope hides, as `hidden` says. -/
def methodNamed (prog : Program) (hidden : Name → Bool) : Place → Option (Expr × Option Ty)
  | .field (.var s) m => do
    guard (!hidden s)
    let fd ← methodValue prog s m
    pure (.funRef fd.name, some (functionTy prog fd))
  | _ => none

/-- The struct `sd` with its destructor as a method that takes `deinit self`,
if it has one: it declares it, or it is `Deinitable`. -/
def withDestructor (prog : Program) (sd : StructDecl) : StructDecl :=
  if sd.trait || sd.methods.any (·.name == destructorName) ||
      !(sd.deinit.isSome || conformsTo prog (.struct sd.name) "Deinitable") then sd
  else { sd with methods := sd.methods ++
    [⟨destructorName, [⟨.deinit, "self", .struct sd.name⟩], .noneType, sd.deinit.getD [.pass], none, .none⟩] }

/-- The program `prog` with a method for each destructor (`withDestructor`),
when `named` holds: some body names one. The declarations in the order of the
text (`Program.order`) do not have it, since the program does not write it. -/
def withDestructors (named : Bool) (prog : Program) : Program :=
  if named then { prog with structs := prog.structs.map (withDestructor prog) } else prog

end MojoGrimoire.Parse
