import MojoGrimoire.Check.LoadOrder
import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.Implicit
import MojoGrimoire.Parse.LateConversions
import MojoGrimoire.Parse.PointerInfer

/-!
The calls of the getter and of the setter of a struct's place, a subscript
`q[i]` or an attribute `q.x` that a method answers (#2047), which of several
declarations each call runs, and which attributes a method answers.

`q[i]` reads with `__getitem__` and `q[i] = e` writes with `__setitem__`, and
`q.x` and `q.x = e` with `__getattr__` and `__setattr__`, to which the name of
the attribute is a string literal.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the attribute `x` of a value of the type `t` is what a method of
its struct answers: the struct has `__getattr__` or `__setattr__`, and no
member `x` of its own, which always comes first. -/
def answersName (prog : Program) (t : Option Ty) (x : Name) : Bool :=
  match t with
  | some (.struct s) => (findStruct prog s).any fun sd =>
      x != fieldEquality && (fieldTy sd x).isNone && (sd.methods.any fun fd => ["__getattr__", "__setattr__"].contains (baseName fd.name)) &&
        !sd.methods.any (baseName ·.name == x)
  | _ => false

/-- Whether the type `t` has the special method `m` from a trait of the library that it
conforms to, so that `__getattr__` is not asked for it. -/
def givenByTrait (prog : Program) (t : Option Ty) (m : Name) : Bool :=
  let traits := match m with
    | "__eq__" | "__ne__" => ["Equatable", "Comparable"]
    | "__lt__" | "__le__" | "__gt__" | "__ge__" => ["Comparable"]
    | "__hash__" => ["Hashable"]
    | _ => []
  traits.any fun k => t.any (conformsTo prog · k)

/-- Whether `x.copy` for an `x` of the type `t`, which cannot be copied, is an attribute
that `__getattr__` answers. -/
def lacksCopy (prog : Program) (t : Option Ty) : Bool :=
  answersName prog t "copy" && t.any fun t => copyingOf prog t == .none && !conformsTo prog t "Copyable"

/-- Whether the struct that the type `t` names declares several methods `m`. -/
def declaresSeveral (prog : Program) (t : Option Ty) (m : Name) : Bool :=
  (declaredMethod prog t (overloadName m 1)).isSome

/-- The call that answers the attribute `x` of the place `p` when `p` is the name of a
struct that has `__getattr__` and no member `x` (#2047). Only a static getter has what it
needs: any other one takes the name of the type for `self`. -/
def TyEnv.typeAttribute? (prog : Program) (env : TyEnv) (p : Place) (x : Name) : Option Expr := do
  let .var s := p | none
  guard ((env.lookup s).isNone && answersName prog (some (.struct s)) x)
  let sd ← findStruct prog s
  guard (!sd.trait && sd.methods.any (baseName ·.name == "__getattr__"))
  let self := if sd.statics.any (baseName · == "__getattr__") then [] else [.place p]
  return .call (methodCallee s "__getattr__") (self ++ [.str x])

/-- Whether the index `i` of a place is known before the program runs: a
constant, or the name of an attribute. -/
def fixedIndex (i : Expr) : Bool := (constInt i).isSome || (attribute? i).isSome

/-- What the index `i` is as an argument, which `infer` infers for an expected
type. -/
def TyEnv.getterArgument (prog : Program) (env : TyEnv) (i : Expr) (infer : Ty → Expr × Option Ty)
    (exp : Ty) : Expr × Option Ty :=
  match attribute? i with
  | some x => env.givenAs prog exp (inferConverted prog exp fun _ => (.str x, some (.str x)))
  | none => infer exp

/-- What the value `q` is as the receiver of its getter `fd`: a value that no
variable holds moves into a getter that takes its own. -/
def TyEnv.getterSelf (prog : Program) (env : TyEnv) (q : Place) (fd : FunDecl) : Expr :=
  match q, fd.params with
  | .deref _ e, { conv := .owned, .. } :: _ => if env.refResult prog e then .place q else e
  | _, _ => .place q

/-- The name `f` of a getter called with the arguments `args`, with the mark that an
operation changes the element through the reference that the getter returns: the
struct has a setter too, and all that the reference may point into may change, such
as the index `k` in `ref [k]` (`MojoGrimoire.Check.refElement`, #1582). A setter stores
back what a reference into anything else gives, as it does for a value. -/
def TyEnv.changingGetter (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) : Name :=
  if (findCallee prog f).any (·.origin.isSome) && !selfElement prog f && lateGetter prog f &&
      env.mutableAt prog (.call f args) then changingMark ++ f else f

/-- The call of the getter `n` of the struct `s` with the receiver `q` and the
arguments `as`: written out with the struct's name, so that it is read late, but
the call of a method where no overload fits, whose error is a method's. A static one takes
no receiver. -/
def TyEnv.getterBuild (prog : Program) (env : TyEnv) (q : Place) (s : Name) (fd : FunDecl) (n : Name)
    (as : List Expr) : Expr :=
  if isNoMatchName n then .method q n as else
  if (findStruct prog s).any (·.statics.contains n) then .call (methodCallee s n) as
  else
    let args := env.getterSelf prog q fd :: as
    .call (env.changingGetter prog (methodCallee s n) args) args

/-- The call of the getter that reads the place of the struct `t`'s value `q` at
the several indices `i`, which `infer` infers for its parameters and `typed` with nothing
expected, with its result and its declaration (`TyEnv.getterCall`, #1599). Of several
getters it is the one that fits best. -/
def TyEnv.boundGetter (prog : Program) (env : TyEnv) (q : Place) (t : Option Ty) (i : Expr)
    (infer : List Param → List Expr) (typed : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty × FunDecl) := do
  let m := getterOf i
  let (s, fd) ← declaredMethod prog t m
  let build := env.getterBuild prog q s fd
  let infer := fun prms =>
    if (declaredMethod prog t (setterOf i)).isSome then laterIndices prog prms (typed.get.map (·.2)) (infer prms) else infer prms
  match methodCandidates prog (.struct s) m with
  | cs@(_ :: _ :: _) =>
    let (e, r) ← env.overloadCall prog cs m (Thunk.mk fun _ => (.place q, t) :: typed.get) true infer build
    return (e, r, { fd with result := r.getD .unknown })
  | _ => return (build m (infer fd.params.tail), some fd.result, fd)

/-- The call of the getter that reads the place of the struct `t`'s value `q` at
the index `i`, with its result and its declaration: the overload that fits
best, the instance of a generic one, or the one declaration. `infer` infers the
index for an expected type. None when the struct has no getter. A literal of one `Int`
stays one where the setter takes the index `mut`, too: it is a value built for the setter
(`MojoGrimoire.Check.requireMutableIndex`, #1582). -/
def TyEnv.getterCall (prog : Program) (env : TyEnv) (q : Place) (t : Option Ty) (i : Expr)
    (infer : Ty → Expr × Option Ty) : Option (Expr × Option Ty × FunDecl) := do
  let m := getterOf i
  let (s, fd) ← declaredMethod prog t m
  let changed := ((setterFor m).bind (declaredMethod prog t ·)).any fun (_, set) => (set.params[1]?).any (·.conv == .mutable)
  let stored := ((setterFor m).bind (declaredMethod prog t ·)).isSome
  let own := env.getterArgument prog i infer
  -- Inferred at most once: an index may hold another subscript, and so on.
  let typed := Thunk.mk fun _ => own .unknown
  let arg := fun (prm : Option Param) =>
    let taken := if changed then prm.map ({ · with conv := .mutable }) else prm
    let given := match prm with
      | none => typed.get.1
      | some p => (env.inferPassed prog p i own).1
    indexArg taken i (if stored then laterIndex prog prm typed.get.2 given else given)
  let build := env.getterBuild prog q s fd
  match (genericMethod prog t m).bind fun g => genericCall prog g [typed.get.2] with
  | some (g, ps, r) => return (build g [arg ps.head?], some r, { fd with name := g, result := r })
  | none =>
  match env.overloadCall prog (methodCandidates prog (.struct s) m) m
      (Thunk.mk fun _ => [(.place q, t), typed.get]) true (fun ps => [arg ps.head?]) build with
  | some (e, r) => return (e, r, { fd with result := r.getD .unknown })
  | none => return (build m (arg (otherParam fd) :: defaultArgs prog (methodCallee s m) 2), some fd.result, fd)

/-- The index `i` of a store as the argument of the setter's parameter `set`, which
`stored` is with nothing else known. An index is bound to the parameter `get` of
the getter first: where that is a `ref` parameter, the index converts to its type
as an argument of the getter does, and a `var` parameter of the setter then
copies what the conversion made (#1770). A getter in the index is called before the
value that is stored. A literal of a list, a set or a
dictionary is copied in the same way. An element of an `Int` is no place that a reference
can name, so it is a value built for a setter that takes the index `mut` (#1582). -/
def TyEnv.storedIndex (prog : Program) (env : TyEnv) (get set : Option Param) (i stored : Expr)
    (infer : Ty → Expr × Option Ty) : Expr :=
  match get.filter (·.conv == .ref) with
  | none => indexArg get (indexValue i) stored
  | some p =>
    let lane := match i with | .place q => env.intElemPlace prog q | _ => false
    if lane && set.any (·.conv == .mutable) then .list .int [stored] else
    let own := env.getterArgument prog i infer
    let literal := match i with
      | .list t _ => t == .unknown
      | .call f _ => f == setCall || f == dictCall
      | _ => false
    let known := (own .unknown).2.filter (· != .unknown)
    if !literal && known.all (· == p.ty) then indexArg get (indexValue i) (eagerValue prog stored) else
    let r := env.inferPassed prog p i own
    let copied := r.2 == some p.ty && set.any (·.conv == .owned) && copyingOf prog p.ty != .implicit
    if copied then .place (.deref "$refView" r.1) else r.1

/-- The value `e` that a setter stores through its last parameter `set`, which
`stored` is where it is an argument: the elements of a tuple in brackets convert
to its type, as they do not in a call (#1770). -/
def setterValue (set : Option Param) (e stored : Expr) (infer : Ty → Expr × Option Ty) : Expr :=
  match set, e with
  | some p, .call f _ => if f == tupleCall && isTupleTy p.ty then (infer p.ty).1 else stored
  | _, _ => stored

/-- The call of the setter that writes `e` to the place of the struct `t`'s
value `q` at the index `i`, among several (`TyEnv.getterCall`), given the
arguments as inferred with nothing expected, and by `infer` for the parameters
of a declaration. None when the struct has one setter. -/
def TyEnv.setterCall (prog : Program) (env : TyEnv) (q : Place) (t : Option Ty) (i : Expr)
    (typed : Thunk (List (Expr × Option Ty))) (infer : List Param → List Expr) : Option Expr := do
  let m := setterOf i
  let (s, _) ← declaredMethod prog t m
  let build := fun n (as : List Expr) => Expr.call (methodCallee s n) (.place q :: as)
  match (genericMethod prog t m).bind fun g => genericCall prog g (typed.get.map (·.2)) with
  | some (g, ps, _) => return build g (infer ps)
  | none => (env.overloadCall prog (methodCandidates prog (.struct s) m) m
      (Thunk.mk fun _ => (.place q, t) :: typed.get) true infer build).map (·.1)

end MojoGrimoire.Parse
