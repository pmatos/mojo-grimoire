import MojoGrimoire.Comptime.OpenCalls
import MojoGrimoire.Parse.PropertySource
import MojoGrimoire.Parse.ShownExtensions

/-!
The calls of the methods that the library gives its types by extensions (#2508):
`Int8.strategy(…)`. Each stands for a call of a function that makes the strategy
(`MojoGrimoire.Parse.propertySources`). Only a call that sees the extension is one
(`MojoGrimoire.Parse.ShownExtensions`), and for any other the type has no such
method.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The names of what is in the brackets of the function for a type of vectors. -/
def laneName : Name := "lane__strategy"
@[inherit_doc laneName] def sizeName : Name := "size__strategy"

/-- The function of `propertySources` that makes a strategy of what `what` says. -/
def strategyOf (what : String) : Name := unwrittenName ("_strategyOf" ++ what)

/-- The function that makes a strategy of vectors of the type `t`, with what the names in
its brackets are, if it is such a type, whose lane may be a parameter. -/
def vectorStrategy? (st : State) (t : Ty) : Option (Name × List (Name × Meaning)) :=
  match t.vector?, t with
  | some v, _ => some (s!"{strategyOf "Vector"}[{laneName}, {sizeName}]",
      [(laneName, .value (st.dtypeOf v.lane) dtypeTy), (sizeName, .value (st.sizeValue v.length) .int)])
  | none, .struct s => match nameParts s with
    | some ("SIMD", [.brackets [(_, t), (_, n)]]) =>
      some (s!"{strategyOf "Vector"}[{Print.exprText 0 t}, {Print.exprText 0 n}]", [])
    | some ("Scalar", [.brackets [(_, t)]]) => some (s!"{strategyOf "Scalar"}[{Print.exprText 0 t}]", [])
    | _ => none
  | none, _ => none

/-- The extension of the type that `k` names which has the method `x`, by the
type of what it makes, with the function that stands for the method and what the names in
the brackets of that function are. A list of `strategy` need not be one of the values that
its argument makes. -/
def extensionOf? (st : State) (x : Name) (k : Meaning) : Option (Name × Name × List (Name × Meaning)) :=
  let texts := strategyMethods.zip [strategyOf "Text", strategyOf "Ascii", strategyOf "Utf8"]
  match k with
  | .type .string => (texts.lookup x).map ("_StringStrategy", ·, [])
  | k => if x != "strategy" then none else match k with
    | .family "SIMD" .. => some ("_SIMDStrategy", strategyOf "Vector", [])
    | .family "Scalar" .. => some ("_SIMDStrategy", strategyOf "Scalar", [])
    | .type (.list _) => some ("_ListStrategy", strategyOf "List", [])
    | .type t => if t == .struct codepointName then some ("_StringStrategy", strategyOf "Codepoint", [])
      else (vectorStrategy? st t).map ("_SIMDStrategy", ·)
    | _ => none

/-- What stands before the `.` of the call `p.m(…)`: a type, also where the name of
one of the library has no meaning of its own, or the type of a value. -/
def receiverType? (r : Reader) (sc : Scope) (p : Place) : M (Option Meaning) := do
  match ← receiverMeaning r sc p with
  | some .dynamic | some (.held _) => return (← typeOf sc (.place (← r.place sc p))).map .type
  | some k => return some k
  | none =>
    let .var x := p | return (← typeOf sc (.place (← r.place sc p))).map .type
    if (sc.names.lookup x).isSome then return none
    if x == "SIMD" || x == "Scalar" then return some (.family x [] [])
    let before ← get
    match (r.ty sc (readType x)).run before with
    | .ok (t, st) =>
      let t := if t == .struct "Codepoint" && Check.builtinName before.source "Codepoint" then codepointTy else t
      if t matches .struct _ && (vectorStrategy? before t).isNone then
        if let .ok (k, st) := (r.meaning { sc with static := true } .unknown (.place p)).run before then
          if t != codepointTy then do set st; return some k
      set st
      return some (.type t)
    | .error _ => return none

/-- The call `p.m(args)` where `m` may be a method of an extension, if it is one:
a call of the function for it, or an error where it is not seen. -/
def extensionCall? (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M (Option Expr) := do
  let some (x, seen) := seenMethod? m | return none
  let shown (e : Name) : M Bool := return seen.contains e && (← get).source.structs.any (·.name == e)
  if p == .var "List" && x == "strategy" && (sc.names.lookup "List").isNone then
    if ← shown "_ListStrategy" then return some (← erroneous sc (.arityMismatch "List" 1 0))
  let some known ← receiverType? r sc p | return none
  let some (e, f, names) := extensionOf? (← get) x known | return none
  unless ← shown e do return some (← erroneous sc (.unknownAttribute (Print.placeText p) x))
  return some (← r.expr { sc with names := names ++ sc.names } (.call f args))

end MojoGrimoire.Comptime
