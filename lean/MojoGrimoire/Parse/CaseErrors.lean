import MojoGrimoire.Parse.CaseTypes
import MojoGrimoire.Parse.TupleTypes

/-!
What can be wrong with the declaration of an `enum` or a `union` (#1810).

Two cases may not have one name, nor a case and a method. The cases of an
`enum` have no parentheses and those of a `union` do. An `enum` has no fields.
A `union` does not hold itself, and what it holds can die, unless the `union`
opts out of `Deinitable` (#2051), and be copied when the `union` can.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a value of the type `t` can be copied, where a tuple or an
`Optional`, which has no declaration yet, can be when what it holds can, and a
vector, which has none yet either, always can. A list or an array can be when
its elements can. What a parameter of the type stands for is asked later. `fuel` bounds how deep it nests. -/
def holdsCopyable (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, .fn ps r _ => (appliedGeneric? r).isNone || ps.types.all (holdsCopyable prog fuel)
  | fuel + 1, .list t | fuel + 1, .array t _ => holdsCopyable prog fuel t
  | _ + 1, .struct s => !prog.structs.any (·.name == s) || copyingOf prog (.struct s) != .none
  | _ + 1, t => t.lanes?.isSome || copyingOf prog t != .none

/-- Whether a value of the type `t` can only be destroyed by a call of a
method (#2051), where a tuple or an `Optional`, which has no declaration yet,
is so when something that it holds is. `fuel` bounds how deep it nests. -/
def holdsUndying (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, .fn ps r _ => (appliedGeneric? r).isSome && ps.types.any (holdsUndying prog fuel)
  | fuel + 1, .list t | fuel + 1, .array t _ => holdsUndying prog fuel t
  | _ + 1, t => lacksBound prog t "Deinitable"

/-- What is wrong with the declaration of the type `t`, whose struct is
`sd`, if anything is. -/
def caseTypeError (prog : Program) (t : CaseType) (sd : StructDecl) : Option CheckError :=
  let shapes := caseShapes t sd
  let bad (what : String) : Option CheckError := some (.invalidCase t.name what)
  let holds (p : Ty → Bool) : Option (Name × Ty) :=
    (shapes.flatMap fun c => c.held.map (c.name, ·)).find? (p ·.2)
  let isFunction : Ty → Bool | .fn _ r _ => (appliedGeneric? r).isNone | _ => false
  let named := sd.methods.any fun fd => isMakerBody fd.body &&
    fd.params.zipIdx.any fun (p, i) => p.name != payloadName (i + 1)
  let clash := sd.methods.find? fun fd => !isMakerBody fd.body && t.cases.any (·.1 == fd.name)
  if let some c := (t.cases.map (·.1)).find? fun c => (t.cases.countP (·.1 == c)) > 1 then some (.duplicate c)
  else if let some fd := clash then some (.duplicate fd.name)
  else if named then bad "a value of a case with a name"
  else if t.cases.any (·.2 != t.union) then
    bad (if t.union then "a case of a union without parentheses" else "a case of an enum with parentheses")
  else if shapes.any (·.held.contains (.struct t.name)) then some (.recursiveStruct t.name)
  else if !t.union then
    if !sd.fields.isEmpty then bad "a field of an enum"
    else if sd.deinit.isSome || sd.copyInit.isSome then some (.traitConformance sd.name "ImplicitlyCopyable")
    else none
  else if (holds isFunction).isSome then bad "a case that holds a function"
  else
    let undying := fun u => !sd.optsOut "Deinitable" && holdsUndying prog 32 u
    let uncopied := fun u => sd.copying != .none && !holdsCopyable prog 32 u
    (holds fun u => undying u || uncopied u).bind fun (c, u) =>
      if undying u then bad "a value that only a call destroys" else some (.uncopyableField t.name c u)

/-- The program `prog` with its types with cases completed (`completeCases`),
or the error of the first that is not declared as one can be
(`caseTypeError`). -/
def withCases (prog : Program) : Except Rejection Program :=
  let wrong := prog.cases.findSome? fun t => do
    let sd ← prog.structs.find? (·.name == t.name)
    pure ⟨t.name, ← caseTypeError prog t sd⟩
  match wrong with
  | some r => .error r
  | none => .ok (completeCases prog)

end MojoGrimoire.Parse
