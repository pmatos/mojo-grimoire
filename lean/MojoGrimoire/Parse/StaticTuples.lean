import MojoGrimoire.Parse.Functions
import MojoGrimoire.Parse.BitSets
import MojoGrimoire.Parse.Range
import MojoGrimoire.Parse.ThroughConstants
import MojoGrimoire.Parse.OptionalMembers

/-!
What a program does with a static tuple (#2060): it makes one from its
elements or from one value for all of them, asks for its `size`, and gets an
element at an index in brackets.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of the elements of the static tuples of the type `t` and their
number, if the program declares it. -/
def staticTuple? (prog : Program) (t : Ty) : Option (Ty × Nat) := do
  let .struct s := t | none
  guard (isStaticTupleName s)
  let .array u n ← (findStruct prog s).bind (·.fields.lookup lanesField) | none
  pure (u, n)

/-- The value that every element of the static tuple `StaticTuple[u, n]()` has
here: a program may rely on none. A type with no literal has none. -/
def emptyElement? : Ty → Option Expr
  | .num t => some (.num (.ofInt t 0))
  | .bool => some (.bool false)
  | _ => none

/-- The static tuple of the type `t` that a call with `n` arguments makes,
which `typed` infers where the types it takes are expected of them. From one
value it takes that for each element, but a list of indices takes a tuple or a
literal as its elements. The call with another number of values
than elements stays, and is outside the subset. -/
def staticCreation? (prog : Program) (env : TyEnv) (t : Ty) (n : Nat) (typed : List Ty → List TypedArg) :
    Option (Expr × Option Ty) := do
  let (u, k) ← staticTuple? prog t
  if (indexType? (typeName t)).any fun (_, k) => k matches .float _ | .special _ | .bool then return (otherType t, some t)
  let rs := typed (List.replicate n u)
  let made (e : Expr) : Expr × Option Ty := (.call (typeName t) [e], some t)
  let filled (e : Expr) := made (.call (functionName "arrayFilled" [Print.tyText (.array u k)]) [e])
  -- The type of a value may not be known before the next round.
  if rs.any (·.2.isNone) then return (.list t (rs.map (·.1)), some t)
  if let [(e, some v)] := rs then
    if v == .array u k then return made e
    if let some r := (indexCount? t).bind (indexListFrom t · v e) then return r
  let some es := rs.mapM (argumentFor prog env u) |
    return (.call (noMatchName (methodCallee (typeName t) "__init__")) (rs.map (borrowedTransfer ·.1)), some t)
  match es.map (storedIn t) with
  | [] => return if k == 0 then made (.list (.array u 0) []) else ((emptyElement? u).map filled).getD (.call (typeName t) [], some t)
  | [e] => return filled e
  | es => return if es.length == k then made (.list (.array u k) es) else (.call (typeName t) es, some t)

/-- The field `f` of the place `p` of the type `t`, where `size` of a static
tuple, or of its type, and `length` of an array is the number of its elements. -/
def memberPlace (prog : Program) (p : Place) (t : Option Ty) (f : Name) : InferredPlace :=
  let owner := t <|> match p with
    | .var x => some (.struct x)
    | _ => none
  -- The names of the fields of a key with its count are those that the library hides.
  if (f == "_value" || f == "_count") && (t matches some (.struct _)) && t.any (fun t => genericOf? (typeName t) == some "CountTuple") then
    ⟨.field p ("$" ++ f.drop 1), t.bind fun t => (fieldOf prog t ("$" ++ f.drop 1)).toOption, false⟩ else
  if let (some (.array _ n), "length") := (t, f) then lengthPlace p n else
  if f == "default_capacity" && owner.any isDequeTy then ⟨.deref "$refItem" (.int 64), some .int, false⟩ else
  let numbers := owner.bind bitCount?
  if let (some n, "size") := (numbers, f) then ⟨.deref "$refItem" (.int n), some .int, false⟩ else
  match owner.bind (staticTuple? prog), f with
  | some (_, n), "size" => ⟨.deref "$refItem" (.int n), some .int, false⟩
  | _, _ => (constantThrough? prog p t f).getD ⟨.field p f, t.bind (fun t => (fieldOf prog t f).toOption), false⟩

/-- The call of the method `m` of the static tuple `p` of the type `pt` with an
index in brackets, or `bitSetCall?`, `tupleCall?` or `optionalCall?`. One past the elements is an error of its instantiation. -/
def staticCall? (prog : Program) (p : Place) (pt : Option Ty) (m : Name) (typed : Thunk (List TypedArg)) : Option (Expr × Option Ty) := do
  if let some r := bitSetCall? p pt m typed <|> pt.bind (tupleCall? prog p · m typed) <|>
      pt.bind (optionalCall? prog p · m typed) then return r
  let (u, n) ← pt.bind (staticTuple? prog)
  guard (isStaticMethod m)
  let i ← ((m.drop 4).dropEnd 1).toInt?
  pure (if 0 ≤ i && i < n then .method p "__getitem__" [.int i] else otherType u, some u)

end MojoGrimoire.Parse
