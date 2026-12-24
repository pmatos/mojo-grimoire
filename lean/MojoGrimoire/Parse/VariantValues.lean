import MojoGrimoire.Check.ByteLength
import MojoGrimoire.Core.Comptime
import MojoGrimoire.Parse.SequenceCalls
import MojoGrimoire.Parse.TupleTypes
import MojoGrimoire.Parse.VariantTypes

/-!
What a program does with the value of a variant (#2059).

`v[T]` is the place of the value that `v` holds, which stops the program
when that value is of another type. The methods that take types in brackets,
such as `v.isa[T]()`, stand for one method for each type (`variantMethod`).
A type that is not one of the variant's is an error of its instantiation.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type that the expression `e` in brackets names, if it is one: a type's
name there may be read as a value (`typeValue?`). -/
def typeOperand? (prog : Program) (e : Expr) : Option Ty :=
  let named (x : Name) : Option Ty :=
    if x.endsWith "]" then ((appliedArguments prog ("Variant[" ++ x ++ "]")).getD []).head? else some (namedType x)
  let t := match e with
    | .place (.var x) => named x
    | .call f [] => (typeValue? f).bind named
    | .place (.index (.var _) (.list t [])) | .call "$type" [.list t []] => some t
    | _ => none
  t.map fun t => Ty.withTuples prog (Ty.bindBuiltin prog t)

/-- The place `v[T]` of the value in the variant `p` of the type `t`, where
`i` is what stands in the brackets, and its type. -/
def variantPlace? (prog : Program) (p : Place) (t : Option Ty) (i : Thunk Expr) : Option (Place × Ty) := do
  let ts ← variantTypes? prog (← t)
  match i.get with
  | .int _ | .str _ | .bool _ => return (.deref "$refVariant" (.list (.list (literalTy 0)) []), .unknown)
  | .call f _ => if (misbinding? f).isSome then return (.deref "$refVariant" (.call f []), .unknown)
  | _ => pure ()
  let u ← typeOperand? prog i.get
  pure (if ts.contains u then .index (.field p (variantField (ts.findIdx (· == u)))) (.int 0)
    else .deref "$refVariant" (otherType u), u)

/-- The types that the method `m` of a variant has in brackets, or that of the
argument of `set`, one of `typed`, after the name of the method. -/
def variantArguments (prog : Program) (m : Name) (typed : Thunk (List (Expr × Option Ty))) : Name × List Ty :=
  let g := (m.takeWhile (· != '[')).toString
  (g, if m == g then typed.get.filterMap fun (e, t) => materialized e t
    else (appliedArguments prog ("Variant" ++ (m.drop g.length).toString)).getD [])

/-- The call of the method `m` of the variant `p` of the type `pt` that is no
call of a method of its struct: `unsafe_get`, which gives the place of the
value, and one for a type that the variant does not have. -/
def variantCall? (prog : Program) (p : Place) (pt : Option Ty) (m : Name)
    (typed : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  let ts ← variantTypes? prog (← pt)
  guard (isVariantMethod m)
  let (g, us) := variantArguments prog m typed
  if g == "set" && m == g && typed.get.length != 1 then
    return (.call (methodCallee (typeName (← pt)) (operatorNoMatch m)) [], some .noneType)
  if us.length != (if g.endsWith "replace" then 2 else 1) then
    return (.call (misboundCallee (if us.isEmpty then .missing "T" else .extra)) [], none)
  let result : Ty := match g with
    | "isa" => .bool
    | "set" => .noneType
    | _ => us.getLastD .unknown
  if let some u := us.find? (annotationErrorIn prog true · |>.isSome) then return (.list (.list u) [], some result)
  if !us.all ts.contains then return (otherType result, some result)
  guard (g == "unsafe_get")
  let (q, u) ← variantPlace? prog p pt (Thunk.mk fun _ => typeValue result)
  pure (.place q, some u)

/-- The name of the method `m` called on a value of the type `pt` with the
arguments `args`: one of a variant for the types that it is called for
(`variantArguments`), and otherwise as `sequenceMethodName` and
`sizedMethodName` give it. -/
def typedMethodName (prog : Program) (pt : Option Ty) (m : Name) (args : List Expr)
    (typed : Thunk (List (Expr × Option Ty))) : Name :=
  match pt.bind (variantTypes? prog) with
  | some ts =>
    if !isVariantMethod m then m else
    let (g, us) := variantArguments prog m typed
    variantMethod g (us.map fun u => ts.findIdx (· == u))
  | none => sizedMethodName prog pt (sequenceMethodName pt m args typed)

end MojoGrimoire.Parse
