import MojoGrimoire.Comptime.Scope
import MojoGrimoire.Check.HeldTypes

/-!
The origins in the types that stand for type parameters (#1822).

For `T` in `f[T: Copyable](x: T) -> T` a call may give the type of a pointer,
of a view, or of a struct that holds one, and each such type names places of
the caller. The copy of `f` cannot name them, and one copy for each place
would be the same code many times. So the copy has an origin parameter for
each origin in the type, `f[o: Origin](x: Pointer[Int, o]) -> Pointer[Int, o]`,
as a program may write itself, and a call finds them as it does those. A copy
of a struct has the parameters as its own, `Self.o`, and the type of a value
of it names their origins (`MojoGrimoire.Core.heldName`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check

/-- The types `ts` with an origin parameter in the place of each origin, which `name` names, from the number `k`
on through all of them. -/
def closedPack (name : Nat → Name) (k : Nat) : List Ty → List Ty
  | [] => []
  | t :: ts => closedTy name k t :: closedPack name (k + (originsIn t).length) ts

/-- The values `params` of the parameters of a declaration, as its copy knows
them: with origin parameters in the place of origins, named after `owner`,
which is `Self.` for a struct. The types of a parameter such as `*Ts` have theirs in turn. -/
def closedParams (owner : String) (params : List (Name × Meaning)) : List (Name × Meaning) :=
  params.map fun (x, m) => match m with
    | .type t => (x, if (originsIn t).isEmpty then m else .type (closedTy (fun k => owner ++ broughtName x k) 0 t))
    | .types y ts texts => (x, .types y (closedPack (fun k => owner ++ broughtName x k) 0 ts) texts)
    | _ => (x, m)

/-- The origins in the types among the values `params`. -/
def paramOrigins (params : List (Name × Meaning)) : List HeldOrigin :=
  params.flatMap fun
    | (_, .type t) => originsIn t
    | (_, .types _ ts _) => ts.flatMap originsIn
    | _ => []

/-- The type `Self` in the struct `x` of the program: it names the origin
parameters of the struct, those that the types for its type parameters bring
after its own. One with no such type has its own where the program writes
them. -/
def State.ownStruct (st : State) (x : Name) : Ty :=
  if ((st.structs.lookup x).map fun (_, params) => paramOrigins params).getD [] == [] then .struct x
  else ownType st.out x

/-- The type's name `x` with the origins `os` for the struct's own parameters,
before those that its type parameters bring. -/
def withOrigins (x : Name) (os : List HeldOrigin) : Name :=
  heldName (heldStruct x) (os ++ (heldParts x).2.drop os.length)

/-- The copy of the struct `s` that is `Self` in the scope `sc`, when the origins
`os` are those of `Self` there: the type of a receiver and `Self` name it with
no other argument (#1822). -/
def ownCopy? (st : State) (sc : Scope) (s : Name) (os : List HeldOrigin) : Option Name := do
  let .type (.struct x) ← sc.names.lookup "Self" | none
  let (b, _) ← st.structs.lookup (heldStruct x)
  guard (b == s && os.all fun (_, o) => o.places.any fun p => (originName? p.root).any (·.startsWith "Self."))
  return x

/-- What the parameter `m` of the struct is, in a value of the type `actual`. -/
def State.settled (st : State) (actual : Name) (m : Meaning) : Meaning :=
  match m with
  | .type t => .type (inHeld st.out (heldStruct actual) (.struct actual) t)
  | m => m

/-- What a pointer may do with the origin `o`, which a type in the scope `sc` gives for an origin parameter that
says `own`. For a `MutOrigin` it is what an origin parameter of the struct or the function around says of itself, so that
`narrowsHeld` finds one that the function may not change. That of a function is known by the types of its parameters. -/
def State.givenKind (st : State) (sc : Scope) (own : PointerKind) (o : PointerOrigin) : PointerKind :=
  match own, o with
  | .changing, .parts [⟨root, []⟩] | .inferred, .parts [⟨root, []⟩] =>
    let self := match sc.names.lookup "Self" with
      | some (.type (.struct s)) => ((st.structs.lookup (heldStruct s)).map (·.1)).getD s
      | _ => ""
    let ofStruct := ((refOrigins st.source self).filter (openRoot ·.1 == root)).map fun (_, ps) =>
      match ps.findSome? (·.canChange?) with
      | some can => if can then .changing else .reading
      | none => .same [root]
    let ofFunction := (sc.within.params.flatMap (originsIn ·.ty)).filterMap fun (k, q) =>
      if q == o && k matches .same _ then some k else none
    ((ofStruct ++ ofFunction).head?).getD own
  | _, _ => own

/-- The place of an origin that the place `p` in the text of a program is. -/
def originPart? : Place → Option OriginPart
  | .var x => some ⟨x, []⟩
  | .field p f => (originPart? p).map fun o => { o with steps := o.steps ++ [if f == "origin" then .origin else .field f] }
  | .index p (.int _) => (originPart? p).map fun o => { o with steps := o.steps ++ [.index] }
  | _ => none

/-- The origin that the argument `e` in brackets is, if it is one. A name that
is none of a type or a value, as `known` tells, is that of an origin
parameter. -/
def givenOrigin? (known : Place → M Bool) (e : Expr) : M (Option PointerOrigin) := do
  let param (p : Place) (o : Name) : M (Option PointerOrigin) := do
    pure (if ← known p then none else some (.parts [⟨openRoot o, []⟩]))
  match e with
  | .call "origin_of" es =>
    let ps := es.mapM fun
      | .place p => originPart? p
      | _ => none
    pure (ps.map fun ps => if ps.isEmpty then .untracked else .of ps)
  | .place (.var "_") => pure (some .open)
  | .place (.var x) => match Parse.namedOrigin? x with
    | some (_, o) => pure (some o)
    | none => param (.var x) x
  | .place p@(.field (.var "Self") o) => param p ("Self." ++ o)
  | .place p@(.field _ "origin") => pure ((originPart? p).map fun o => .parts [o])
  | _ => pure none

end MojoGrimoire.Comptime
