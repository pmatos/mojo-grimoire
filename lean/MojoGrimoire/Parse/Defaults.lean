import MojoGrimoire.Check.Traits
import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.Implicit
import MojoGrimoire.Parse.MlirCalls

/-!
Comparison methods supplied by a struct's traits (#194). Put each default
in the struct alongside its source methods, so operators, named calls and
calls through a trait all find the same declaration. The field comparison
in the default equality is instantiated only when the method is needed.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The defaults available on `sd`, by the traits that it names and those that
they inherit. The two non-strict comparisons use
the strict comparison directly, independently of any override of `__gt__`,
and `is not` is `is` turned round, where the struct has that (#2047).
A call through the trait names the implementation of the trait signature,
even when the source also has a method with a different signature. -/
def comparisonDefaults (prog : Program) (sd : StructDecl) : List FunDecl :=
  let t := Ty.struct sd.name
  let params : List Param := [⟨.read, "self", t⟩, ⟨.read, defaultOther, t⟩]
  let method (name : Name) (e : Expr) : FunDecl :=
    { name, params, result := .bool, body := [.ret (some e)] }
  let a := Expr.place (.var "self")
  let b := Expr.place (.var defaultOther)
  let call (m : Name) := Expr.call (methodCallee sd.name m)
  let eqs := [method "__eq__" (.method (.var "self") fieldEquality [b]),
    method "__ne__" (.unary .not (call "__eq__" [a, b]))]
  let ord := [method "__gt__" (call "__lt__" [b, a]),
    method "__le__" (.unary .not (call "__lt__" [b, a])),
    method "__ge__" (.unary .not (call "__lt__" [a, b]))]
  let ids := [method "__isnot__" (.unary .not (call "__is__" [a, b]))]
  let traits := boundNames prog (prog.structs.length + 1) sd.conformances
  (if traits.contains "Comparable" then eqs ++ ord
  else if traits.contains "Equatable" then eqs else []) ++
    if traits.contains "Identifiable" && sd.methods.any (baseName ·.name == "__is__") then ids else []

/-- The methods `ds` of the struct `s`, with those of the name `m` renamed so
that the one that a trait calls has the name `m` itself: the declaration of
the trait's own signature among several, or none of them when the trait's
default `supplied` takes that name. -/
def comparisonNames (s : Name) (supplied : Bool) (m : Name) (ds : List FunDecl) : List FunDecl :=
  let own := ds.filter (baseName ·.name == m)
  let first := (own.find? (traitComparison s)).map (·.name)
  ds.map fun fd =>
    if baseName fd.name != m then fd
    else if supplied then { fd with name := overloadName m (((overloadIndex fd.name).getD 0) + 1) }
    else if some fd.name == first then { fd with name := m }
    else if fd.name == m && first.isSome then { fd with name := first.getD m }
    else fd

/-- A matching declaration replaces the default. Methods of other
signatures remain candidates for a source call, with the default under
the trait's name (`comparisonNames`). Leave malformed and repeated declarations in place for
their own diagnostics. A trait has no default of its own here. -/
def withDefaults (prog : Program) (sd : StructDecl) : StructDecl :=
  if sd.trait then sd else
  let own (m : Name) := sd.methods.filter (baseName ·.name == m)
  let given := comparisonDefaults prog sd
  let defaults := given.filter fun d =>
    match own d.name with
    | [] => true
    | [fd] => (operatorMisfit fd).isNone && !traitComparison sd.name fd
    | ds => decide (ds.map (·.name)).Nodup && !ds.any (traitComparison sd.name)
  let named := if given.isEmpty then [] else "__lt__" :: given.map (·.name)
  let methods := named.foldl (init := sd.methods) fun ds m =>
    if decide ((own m).map (·.name)).Nodup then
      comparisonNames sd.name (defaults.any (·.name == m)) m ds
    else ds
  { sd with methods := methods ++ defaults }

/-- Append each supplied method to the recorded member order too, keeping
the source declarations and their order intact. A trait has no comparisons
to supply: they are its structs' own. -/
def supplyComparisons (prog : Program) : Program :=
  let structs := prog.structs.map (withDefaults prog)
  let order := prog.order.map fun
    | .func i => .func i
    | .struct i ms =>
      match prog.structs[i]?, structs[i]? with
      | some sd, some expanded =>
        let start := sd.methods.length
        .struct i (ms ++ (List.range' start (expanded.methods.length - start)).map .method)
      | _, _ => .struct i ms
  { prog with structs, order }

/-- Pick among the declarations of the operator's method `fd` of the struct
`s`: its overloads, a comparison's default included (#2047), or the instance
of a generic one for the other operand's type. The receiver here is the one
being considered in either direction. A method declared once keeps that
lookup's result. When none fits, or two fit equally well, the declaration
has a name that says so, and the operator turns to the other direction. -/
def TyEnv.operatorTarget (prog : Program) (env : TyEnv) (s : Name) (fd : FunDecl)
    (reflected : Bool) (a b : Expr × Option Ty) : FunDecl :=
  if let some g := genericMethod prog (some (.struct s)) fd.name then
    match genericCall prog g [(if reflected then a else b).2] with
    | some (i, ps, r) =>
      { fd with name := i, params := fd.params.take 1 ++ ps, result := r }
    | none => fd
  else
  let cands := methodCandidates prog (.struct s) fd.name
  if cands.length < 2 then fd else
    let args := if reflected then [b, a] else [a, b]
    match pickOverload prog (args.map fun (e, t) => env.resArg prog e t) cands with
    | .one c => c.fd
    | .ambiguous => { fd with name := ambiguousName fd.name }
    | .noneFit => { fd with name := operatorNoMatch fd.name }

/-- The call of the method `m` that the struct `s` declares, with the operand
`a` as its receiver and `b` as its argument: of the overload that fits best,
or of its one declaration (#2047). An operator without a reflected method is
this call. -/
def TyEnv.operandCall (prog : Program) (env : TyEnv) (s m : Name) (a b : Expr × Option Ty) :
    Expr × Option Ty :=
  let build := fun n as =>
    Expr.call (methodCallee s (if isNoMatchName n then operatorNoMatch m else n)) (a.1 :: as)
  let passed := fun (ps : List Param) => match ps with
    | prm :: _ => [(operandFor prog prm b).1]
    | [] => [b.1]
  match env.overloadCall prog (methodCandidates prog (.struct s) m) m (Thunk.mk fun _ => [a, b]) true
      passed build with
  | some r => r
  | none =>
    let sig := (declaredMethod prog (some (.struct s)) m).map fun (_, fd) => funSig fd true
    (build m (passed (sig.elim [] (·.params))), sig.map (·.result))

/-- The operator that the callee `f` stands for on the operands that `args`
gives, if it is `is` or `is not`: the method of the left one's struct (#2047),
or the test of an optional value (`identity`). A chain of comparisons gives
what the first of them does (`chainCall`), or a static method called through a value,
which gives what the method does (`throughValueCall`). A call that inline MLIR is comes here too (`mlirCall?`). -/
def TyEnv.identity (prog : Program) (env : TyEnv) (f : Name)
    (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) :=
  if f == chainCall then some (.call chainCall (args.get.map (·.1)), args.get.head?.bind (·.2)) else
  if f == throughValueCall then some (.call throughValueCall (args.get.map (·.1)), args.get.getLast?.bind (·.2)) else
  if f != isCall && f != isNotCall then mlirCall? prog f args else
  match args.get with
  | [a, b] =>
    let m := if f == isCall then "__is__" else "__isnot__"
    match declaredMethod prog a.2 m with
    | some (s, _) => some (env.operandCall prog s m a b)
    | none => some (MojoGrimoire.Parse.identity prog (f == isNotCall) (unsettledElement a) (unsettledElement b))
  | _ => none

end MojoGrimoire.Parse
