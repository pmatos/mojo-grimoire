import MojoGrimoire.Check.Env
import MojoGrimoire.Check.Binding
import MojoGrimoire.Core.ReferenceResult

/-!
The types of functions used as values (#418). A function of the program
named where a value is expected is a value of a function type: its
parameters, with their names and conventions, its result and its effect, that
it may raise or that it follows the conventions of C (`funTy`). Calling such a value takes the parameters of its type
(`fnSig`). A value converts to a function type that differs from its own
in the names of its parameters (`fnConverts`), but for one that only its name
gives an argument in either type (`keywordsAgree`, #1740). A function named directly
also converts when the target takes as `var` or `mut` a parameter it takes
`read`, or may raise where the function does not (`nameConverts`). No
function converts between the conventions of C and Mojo's own (#1907).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The origin that the function with the signature `sig` names in brackets, where its type leaves the origin to the
argument as it does for `Pointer[T, _]` (#2504): the only one named so, which stands in one place, before every
origin with no name. -/
def givenByArgument? (sig : Signature) : Option Name :=
  let given := sig.params.flatMap fun p => (originParts p.ty).filterMap fun x =>
    if isOpenRoot x.root then some (x.root, x.root == openRoot p.name) else none
  match given with
  | (r, false) :: rest =>
    if rest.all (·.2) && !(originParts sig.result).any (·.root == r) then some r else none
  | _ => none

/-- The type `t` of the parameter `x` of a function, in the type of the function: an origin that the
caller gives has no name there, `Pointer[T, _]`, nor has the one in `named` (`givenByArgument?`). -/
def unnamedOrigin (x : Name) (named : Option Name) : Ty → Ty :=
  mapOrigins fun k o => match o with
    | .parts [⟨r, []⟩] =>
      if r == openRoot x || named == some r then (if k == .same [r] then .inferred else k, .open) else (k, o)
    | _ => (k, o)

/-- The type of the function `fd` used as a value (#418): its parameters
but an `out` one, with their names and conventions, how each takes an
argument and its default value (#1740), its result, which an `out` parameter
gives when it has one, and its effect. -/
def funTy (prog : Program) (fd : FunDecl) : Ty :=
  let sig := funSig fd false
  -- A function that stands for a method has the default values of the method.
  let key := match decodeInstance fd.name with
    | some (g, args) => if g == "$method" then ".".intercalate args else g
    | none => fd.name
  let ps := formals ((prog.markers.lookup key).getD {}) ((prog.defaults.lookup key).getD []) fd.params
  let ps := ps.map fun p => { p with
    -- The place that a reference comes from names its parameter as the function does.
    name := if p.name == "$self" && fd.origin.isNone then "self" else p.name
    default := p.default.map fun e => if (defaultText? e).isNone then keptDefault key p.name else e }
  fd.raises.fnTy (.ofList ((sig.params.zip ps).map fun (p, f) => (f.encode, p.conv, unnamedOrigin p.name (givenByArgument? sig) p.ty))) sig.result

/-- The type of the function `fd` as a value, with its result as a reference if it is one.
One with a `ref` parameter is no value of a program that runs, whatever its result (#934). -/
def functionTy (prog : Program) (fd : FunDecl) : Ty :=
  match funTy prog fd, fd.origin with
  | t@(.fn ps r effect), some os => if takesReference t then t else .fn ps (referenceResult os r) effect
  | t, _ => t

/-- The parameters of a function type as those of a signature: a parameter
written with no name has the empty name, which no argument names. One that takes its argument directly
keeps the mark (`directMark`). -/
def fnParamList (ps : FnParams) : List Param :=
  ps.toList.map fun (x, c, t) => ⟨c, (typeFormal x).name ++ if x.any (·.endsWith directMark) then directMark else "", t⟩

/-- The signature of a call of a value of the function type with the
parameters `ps` and the result `r`: it returns a value, never a
reference. -/
def fnSig (ps : FnParams) (r : Ty) : Signature := ⟨none, fnParamList ps, r, none, false⟩

mutual
/-- Whether the types `a` and `b` are the same but for the names of the
parameters of nested functions, where neither takes an argument by its name
alone. Binding a place also ignores these names inside collections.
Conversion requires exact element types. -/
def sameShape (a b : Ty) (bound : Bool := false) : Bool :=
  match a, b with
  | .fn ps r e, .fn qs u f => paramsSameShape ps qs bound && sameShape r u bound && e == f
  | .list t, .list u => if bound then sameShape t u true else t == u
  | .array t n, .array u m => n == m && (if bound then sameShape t u true else t == u)
  | a, b => a == b

/-- Whether the parameters `ps` and `qs` have the same conventions and
types, in order, but for their names (`sameShape`). -/
def paramsSameShape (ps qs : FnParams) (bound : Bool) : Bool :=
  match ps, qs with
  | .nil, .nil => true
  | .cons x c t ps, .cons y d u qs =>
    keywordsAgree x y && c == d && sameShape t u bound && paramsSameShape ps qs bound
  | _, _ => false
end

/-- Whether a parameter of the convention `c` takes what one of the
convention `d` is given: the same convention, or `read` for any. A
function whose parameter is `read` can be called with an argument it may
take or change, so it converts to a type whose parameter is `var` or
`mut`, and not the other way round (#418). -/
def convAccepts (c d : Conv) : Bool := c == d || c == .read

/-- Whether a value of the function type with the parameters `ps` is one
of the function type with the parameters `qs`: as many, each of the same
type but for names, which must agree where only the name gives an argument
(`keywordsAgree`), and each accepting what the other's is given
(`convAccepts`). -/
def fnParamsConvert : FnParams → FnParams → Bool
  | .nil, .nil => true
  | .cons x c t ps, .cons y d u qs =>
    keywordsAgree x y && convAccepts c d && sameShape t u && fnParamsConvert ps qs
  | _, _ => false

/-- Whether a function of the program, of the function type `a`, named as
a value, converts implicitly to the other function type `e`: the same but
for parameter names, with parameters that accept what the other's are
given (`fnParamsConvert`), the same result and type of errors, and a function that
does not raise where one may, whatever the type of its errors (#418, #1918). A function of the conventions of C converts to a
type of the same conventions alone (#1907). Two types of which one is no function type do
not convert. -/
def nameConverts : Ty → Ty → Bool
  | .fn ps r a, .fn qs u b => sameShape r u &&
    (a == b && fnParamsConvert ps qs || a == .plain && b == .mayRaise && fnParamsConvert ps qs.unraised)
  | _, _ => false

/-- Whether the function `fd` has origins in brackets for its `ref` parameters that say whether each argument may be
changed, `def f[o: ImmOrigin](ref[o] s: S)`. Its type is one of its own, which converts to none that a
program writes (#934). -/
def fixedOrigins (prog : Program) (fd : FunDecl) : Bool :=
  let refs := ((prog.markers.lookup fd.name).getD {}).refs
  let fixed (p : Param) := ((refs.lookup p.name).filter (!·.isEmpty)).any (·.all (·.canChange?.isSome))
  fd.params.any fixed && fd.params.all fun p => p.conv != .ref || fixed p

/-- Whether the function `fd` is a value of compile time of the type `t`: its name converts to it, and a reference
that `t` gives covers the one that `fd` returns (`resultConverts`, #934). -/
def constantConverts (prog : Program) (fd : FunDecl) (t : Ty) : Bool :=
  !fixedOrigins prog fd && match funTy prog fd, t, fd.origin with
  | .fn ps r a, .fn qs u b, some os =>
    let byPosition (ps : FnParams) := resultByPosition ((fnParamList ps).map (·.name))
    if (referenceResult? u).isNone then nameConverts (.fn ps r a) t else
      nameConverts (.fn ps r a) (.fn qs r b) && resultConverts (byPosition ps (referenceResult os r)) (byPosition qs u)
  | u, _, _ => nameConverts u t

/-- The functions named `f` of the program that are a value of the type `t`, where that type is expected (#934). -/
def valuesOf (prog : Program) (f : Name) (t : Ty) : List FunDecl :=
  prog.funs.filter fun fd => baseName fd.name == f &&
    if takesReference t then constantConverts prog fd t else nameConverts (functionTy prog fd) t

/-- Whether the parameters `ps` and `qs` have the same conventions and
exactly the same types, in order, whatever their own names, unless only its
name gives one of them an argument (`keywordsAgree`). -/
def paramsRenamed : FnParams → FnParams → Bool
  | .nil, .nil => true
  | .cons x c t ps, .cons y d u qs => keywordsAgree x y && c == d && t == u && paramsRenamed ps qs
  | _, _ => false

/-- Whether a value of the function type `a` converts implicitly to the
other function type `e`: the same but for the names of its own
parameters (`paramsRenamed`). The function types inside its parameters
and its result keep their names (#1398). Only a function's name
converts further (`nameConverts`). -/
def fnConverts : Ty → Ty → Bool
  | .fn ps r x, .fn qs u y => paramsRenamed ps qs && r == u && x == y
  | _, _ => false

/-- Whether `actual` and `expected` are views of elements of one type,
whatever each may do to them (#1225). What the view was taken from decides
whether it can be passed as one that changes them (`viewMisfit`). -/
def viewConverts : Ty → Ty → Bool
  | .listIter t (.view _), .listIter u (.view _) => t == u
  | _, _ => false

/-- Whether a value of type `actual` converts implicitly to `expected`:
a function as `fnConverts` says, a literal to a `String` (#238), a view as
`viewConverts` says, or a pointer as `pointerConverts` does (#1822). -/
def converts (actual expected : Ty) : Bool :=
  fnConverts actual expected || (actual matches .str _) && expected == .string ||
    viewConverts actual expected || pointerConverts actual expected

/-- Whether a value of type `actual` fits `expected`: of that type, a
function's name that converts to it (`nameConverts`), or a value that
converts to it (`converts`). -/
def implicitlyFits (actual expected : Ty) : Bool :=
  actual == expected || nameConverts actual expected || converts actual expected

/-- Every type has a positive size, for the termination of checks that
recurse into the parts of a call of a value. -/
theorem Ty.sizeOf_pos (t : Ty) : 0 < sizeOf t := by
  cases t <;> simp +arith

/-- A type that is no function type converts to none. -/
theorem fnConverts_of_notFn {t : Ty} (h : ∀ ps r x, t ≠ .fn ps r x) (u : Ty) : fnConverts t u = false := by
  cases t <;> cases u <;> simp_all [fnConverts]

/-- No type converts to `Int` as a function type does. -/
theorem fnConverts_int (t : Ty) : fnConverts t .int = false := by
  cases t <;> rfl

/-- No type converts to `Bool` as a function type does. -/
theorem fnConverts_bool (t : Ty) : fnConverts t .bool = false := by
  cases t <;> rfl

/-- No type converts to a list as a function type does. -/
theorem fnConverts_list (t u : Ty) : fnConverts t (.list u) = false := by
  cases t <;> rfl

end MojoGrimoire.Check
