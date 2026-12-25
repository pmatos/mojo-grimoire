import MojoGrimoire.Parse.CaseTypes
import MojoGrimoire.Parse.TupleTypes

/-!
What can be wrong with the declaration of an `enum` or a `union` (#1810).

A case takes no decorator. Two cases may not have one name, nor a case and a
method. The cases of an `enum` have no parentheses and those of a `union` do,
with types in them and nothing else. An `enum` has no fields.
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

/-- What is wrong with what the case with the maker `fd` of the type `t` holds: a
name or a default value of any part, then the first part with a `var` or `ref`,
which declares nothing there, or that is a value where a type is expected. -/
def payloadError (prog : Program) (t : Name) (fd : FunDecl) : Option CheckError :=
  let held := fd.params.zip (heldBy? fd.body)
  let labelled := held.zipIdx.any fun ((p, e), i) => p.name != payloadName (i + 1) ||
    e matches .call "$set" _ | .call "$var" [.call "$set" _] | .call "$ref" [.call "$set" _]
  if labelled then some (.invalidCase t "a value of a case with a name") else
  held.findSome? fun
    | (_, .call "$var" [.transfer _]) | (_, .call "$ref" [.transfer _]) => some (.invalidType .unknown)
    | (⟨_, _, .struct f⟩, .transfer _) => if prog.funs.any (·.name == f) then some (.valueAsType f) else none
    | (_, .transfer _) => none
    | _ => some (.valueAsType "")

/-- What is wrong with the members of the type `t` in the order of the text, its
struct being `sd`: a case takes no decorator, and an `enum` has no field. -/
def caseMemberError (prog : Program) (t : CaseType) (sd : StructDecl) : Option CheckError :=
  if sd.fields.isEmpty && prog.decorators.isEmpty then none else
  let members := (prog.order.findSome? fun
    | .struct i ms => if (prog.structs[i]?).any (·.name == sd.name) then some ms else none
    | _ => none).getD []
  members.findSome? fun
    | .field _ => if t.union then none else some (.invalidCase t.name "a field of an enum")
    | .method i =>
      let k := (sd.methods.take i).countP (isMakerBody ·.body)
      if (sd.methods[i]?).any (isMakerBody ·.body) && (prog.decorators.lookup (caseKey t.name k)).isSome then
        some (.invalidDecorator "case") else none
    | _ => none

/-- What is wrong with the first case of the type `t`, whose struct is `sd`, that
is not declared as one can be: its name is that of a case before it, it has
parentheses in an `enum` or none in a `union`, or what it holds is wrong
(`payloadError`). An unknown name in a case before it comes first. -/
def caseShapeError (prog : Program) (t : CaseType) (sd : StructDecl) : Option CheckError :=
  let makers := sd.methods.filter (isMakerBody ·.body)
  let unknown (k : Nat) : Option CheckError := (makers.take k).findSome? fun fd =>
    fd.params.findSome? fun p => (typeNameError prog p.ty).filter fun
      | .unknownVariable x => !x.contains '.'
      | _ => false
  t.cases.zipIdx.findSome? fun ((c, parens), k) => (·.map ((unknown k).getD ·)) <|
    if (t.cases.take k).any (·.1 == c) then some (.duplicate c)
    else if parens != t.union then some (.invalidCase t.name
      (if t.union then "a case of a union without parentheses" else "a case of an enum with parentheses"))
    else (makers[k]?).bind (payloadError prog t.name)

/-- What is wrong with the declaration of the type `t`, whose struct is
`sd`, if anything is. An unknown trait comes before what is wrong with its cases. -/
def caseTypeError (prog : Program) (t : CaseType) (sd : StructDecl) : Option CheckError :=
  let shapes := caseShapes t sd
  let holds (p : Ty → Bool) : Option (Name × Ty) :=
    (shapes.flatMap fun c => c.held.map (c.name, ·)).find? (p ·.2)
  let isFunction : Ty → Bool | .fn _ r _ => (appliedGeneric? r).isNone | _ => false
  let clash := sd.methods.find? fun fd => !isMakerBody fd.body && t.cases.any (·.1 == fd.name)
  let unknown := sd.conformances.findSome? fun k => (Check.nameError prog true k).filter (· matches .unknownVariable _)
  if let some e := caseMemberError prog t sd <|> caseShapeError prog t sd then some (unknown.getD e)
  else if let some fd := clash then some (.duplicate fd.name)
  else if shapes.any (·.held.contains (.struct t.name)) then some (.recursiveStruct t.name)
  else if !t.union then
    if sd.deinit.isSome || sd.copyInit.isSome then some (.traitConformance sd.name "ImplicitlyCopyable") else none
  else if (holds isFunction).isSome then some (.invalidCase t.name "a case that holds a function")
  else
    let undying := fun u => !sd.optsOut "Deinitable" && holdsUndying prog 32 u
    let uncopied := fun u => sd.copying != .none && !holdsCopyable prog 32 u
    (holds fun u => undying u || uncopied u).bind fun (c, u) =>
      if undying u then some (.invalidCase t.name "a value that only a call destroys") else some (.uncopyableField t.name c u)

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
