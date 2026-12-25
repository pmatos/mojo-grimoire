import MojoGrimoire.Check.PointerTypes
import MojoGrimoire.Check.SignatureForm

/-!
Methods that a call names by their struct, where the struct has origin parameters (#1822):
`V[origin_of(a)].make(p)`, whose brackets say what `Self.o` is, and `V.make(p)`, whose arguments say it.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The callee of the method `m` of a struct that a call names `s`, with the origins that it gives. -/
def namedCallee (s m : Name) : Name := s ++ "." ++ m

/-- The origin parameters of the struct that a call names `s`, each with the origin that the name gives, or
none when it leaves it to the arguments: `V.m` and `V[_].m`. -/
def namedOrigins (prog : Program) (s : Name) : List (Name × Option HeldOrigin) :=
  match ownType prog (heldStruct s) with
  | .struct u =>
    let own := (heldParts u).2.flatMap (·.2.places.map (·.root))
    let given := (heldParts s).2
    if given.length == own.length then (own.zip given).map fun (o, g) => (o, if g.2 == .open then none else some g)
    else own.map (·, none)
  | _ => []

/-- The type `t` of a signature where each origin parameter in `named` that has an origin is that one: places
of the caller, whatever the parameters are called (`callerRoot`). -/
def inNamed (named : List (Name × Option HeldOrigin)) (t : Ty) : Ty :=
  mapOrigins (fun k o =>
    let k := match k with
      | .same [x] => match (named.lookup x).join with
        | some (.same ys, _) => .same (ys.map callerRoot)
        | some (l, _) => l
        | none => k
      | k => k
    let o := match o with
      | .parts [⟨x, _⟩] => match (named.lookup x).join with
        | some (_, .parts qs) => .parts (qs.map fun q => { q with root := callerRoot q.root })
        | some (_, p) => p
        | none => o
      | o => o
    (k, o)) t

/-- The signature `sig` of the method `m` of the struct that the call names `s`. An origin parameter that
neither the name nor a parameter of the method gives is an argument too few. -/
def namedSignature (prog : Program) (s m : Name) (sig : Signature) : Except CheckError Signature :=
  let given := namedOrigins prog s
  let refs := refOrigins prog (heldStruct s ++ "." ++ m)
  let named := sig.params.flatMap (originParts ·.ty) ++ refs.flatMap (·.2)
  if given.any fun (x, o) => o.isNone && named.all (·.root != x) then
    throw (.arityMismatch (heldStruct s) given.length 0)
  else if given.all (·.2.isNone) then pure sig
  else
    -- The name of a parameter `ref [Self.o] x` in a type stands for `Self.o` too.
    let given := given ++ refs.filterMap fun (x, os) => match os with
      | [q] => (given.lookup q.root).map (x, ·)
      | _ => none
    pure { sig with params := sig.params.map (fun p => { p with ty := inNamed given p.ty }), result := inNamed given sig.result }

end MojoGrimoire.Check
