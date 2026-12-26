import MojoGrimoire.Check.Env
import MojoGrimoire.Core.Pack
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Parse.Words

/-!
The type of a tuple whose elements have the types that a parameter in brackets
stands for: `Tuple[*Ts]` (#2052). `Tuple[...]` leaves the types open, as `Tuple` alone does.
A `Variant` of any types is written the same way.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The generic types of the library that take any number of types. -/
def packedGenerics : List Name := ["Tuple", "Variant"]

/-- The name `Ts` in the type `Tuple[*Ts]` or `Variant[*Ts]`. -/
def packedTypes? : Ty → Option Name
  | .fn ps g _ => match (appliedGeneric? g).filter packedGenerics.contains, ps.toList with
    | some _, [(_, _, t)] => packTyName? t
    | _, _ => none
  | _ => none

/-- The error of the type `t` where it is a tuple type with `*Ts` beside other types, or
with one left open among them. -/
def tupleMisfit? : Ty → Option CheckError
  | .fn ps g _ =>
    let ts := ps.toList.map (·.2.2)
    if appliedGeneric? g != some "Tuple" then none else
    if ts.length > 1 && ts.any (packTyName? · |>.isSome) then some .badUnpack else
    if ts.contains (.struct "_") then some (.arityMismatch "Tuple" ts.length (ts.length - 1)) else none
  | _ => none

/-- Whether `*` stands before one of the arguments in the brackets that the tokens
begin with, where `depth` counts the brackets around. -/
def unpacksArgument (depth : Nat) : List Token → Bool
  | ⟨.sym a, _⟩ :: ts =>
    let next := ts.head?.any (·.tok == .sym "*")
    if a == "[" then depth == 0 && next || unpacksArgument (depth + 1) ts
    else if a == "]" then depth > 1 && unpacksArgument (depth - 1) ts
    else depth == 1 && a == "," && next || unpacksArgument depth ts
  | _ :: ts => depth > 0 && unpacksArgument depth ts
  | [] => false

/-- Reads the arguments of a tuple type up to `]`, where `type` reads a type: each is one, or
`*Ts` (`packTy`), but not `*_`. `fuel` bounds their number. -/
def packedArgs (type : P Ty) : Nat → P (List Ty)
  | 0 => fail "expected `]`"
  | fuel + 1 => do
    let t ← if ← acceptSym "*" then do
        if (← peek) == some (.ident "_") then fail "expected the name of types after `*`"
        let .struct s ← type | fail "expected the name of types after `*`"
        pure (packTy s)
      else type
    if ← acceptSym "," then return t :: (← packedArgs type fuel)
    expectSym "]"
    pure [t]

/-- Reads the brackets of `g[*Ts]` or `g[...]`, if they are next, where `g` is `Tuple` or
`Variant` and `type` reads a type. `Variant[]` is a variant that holds no type. -/
def packedTuple (g : Name) (type : P Ty) : P (Option Ty) := do
  let toks := (← get).toks
  if toks matches ⟨.sym "[", _⟩ :: ⟨.sym "...", _⟩ :: ⟨.sym "]", _⟩ :: _ then
    expectSym "["
    expectSym "..."
    expectSym "]"
    return some (.struct g)
  if g == "Variant" && toks matches ⟨.sym "[", _⟩ :: ⟨.sym "]", _⟩ :: _ then
    expectSym "["
    expectSym "]"
    return some (appliedTy g [])
  if !unpacksArgument 0 toks then return none
  expectSym "["
  some <$> appliedTy g <$> packedArgs type toks.length

end MojoGrimoire.Parse
