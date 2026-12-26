import MojoGrimoire.Parse.PointerInfer
import MojoGrimoire.Parse.OverloadCalls

/-!
Braces as an argument that no initializer takes, and those that give a size (#1917).

`f({1, 2})` makes a value of the parameter's struct from what the braces hold. When no
initializer of the struct takes it, the argument does not fit.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether an `@implicit` initializer of the struct `t` could take a value that braces make: the braces hold something,
and either the initializer takes any type or `made` says that they make a value of the type that it takes. One of a
number or a `String` they may make of anything. The conversion of the braces is then chosen, though no initializer
takes what they hold (#1917). -/
def convertsBraces (prog : Program) (t : Ty) (args : List Expr) (made : Ty → Bool) : Bool :=
  !args.isEmpty && (findStruct prog (typeName t)).any fun sd =>
    isArchetype prog sd.name || sd.implicitInits.contains openInitPlace ||
      (initCandidates prog sd).any fun c => c.implicit && c.fd.params.head?.any fun p => match p.ty with
        | .bool => args.length == 1
        | .string => true
        | u => u.isNum || made u

/-- The creation `e` that braces stand for as an argument: a fault of the argument when no initializer takes what
they hold (#1917), unless a conversion was chosen for them (`converts`, `convertsBraces`). -/
def fittingBraces (prog : Program) (env : TyEnv) (converts : List Expr → Bool) : Expr → Expr
  | e@(.call f args) =>
    let fits := match callSig prog f with
      | .ok sig => sig.params.length == args.length && (args.zip sig.params).all fun (a, p) => takes a p
      | .error _ => (caseFault? f).isSome
    if fits || converts args then e else .call (CaseFault.unfit f).callee args
  | e => e
where
  /-- Whether the parameter `p` takes `a`, if inference knows the type of `a`. -/
  takes (a : Expr) (p : Param) : Bool := match env.leafTy prog a with
    | none => true
    | t => a matches .place _ || (argConversions (env.resArg prog a t) p).isSome

/-- The braces of an argument for a parameter of the type `t`, which is only known by its traits: `asked` when an
initializer that a trait asks for takes what they hold, or else `own`, the set or the dictionary that they are by
themselves. An argument that is neither does not fit. -/
def openBraces (prog : Program) (env : TyEnv) (t : Ty) (asked : Expr × Option Ty) (own : Option (Expr × Option Ty)) :
    Expr × Option Ty :=
  if asked.2 == some t && fittingBraces prog env (fun _ => false) asked.1 == asked.1 then asked else
  match own with
  | some (e, some u) => (e, some u)
  | _ => (.call (CaseFault.unfit (typeName t)).callee [], some t)

/-- The braces `{capacity = n, …}` where a dictionary or a deque of the type `exp` is
expected, with the `names` before what `elements` gives: a value with that size. Other
names, and values of other types, make none. -/
def sizedBraces? (exp : Ty) (names : List (Option Name)) (elements : List Ty → List (Expr × Option Ty)) :
    Option (Expr × Option Ty) := do
  let sizes := (genericOf? (typeName exp)).elim [] sizeKeywords
  guard (!sizes.isEmpty && names.Nodup && names.all fun x => sizes.any (some ·.1 == x))
  let type (x : Option Name) := if sizes.any fun (y, e) => some y == x && e matches .bool _ then Ty.bool else .int
  let es := (elements (names.map type)).map (splitKeyword ·.1 |>.2)
  guard (((elements []).zip names).all fun (r, x) => (materialized (splitKeyword r.1).2 r.2) == some (type x))
  pure (.call (methodCallee (typeName exp) "$sized") (sizes.map fun (y, e) => ((names.idxOf? (some y)).bind (es[·]?)).getD e),
    some exp)

end MojoGrimoire.Parse
