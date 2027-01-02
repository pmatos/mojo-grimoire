import MojoGrimoire.Check.Evaluated
import MojoGrimoire.Comptime.KnownIndices
import MojoGrimoire.Comptime.Members

/-!
Calls of functions that the compiler evaluates itself, in a type or a constant (#1814).

A call in the length of an array stays as it is written, `Array[Int, f(1)]`, and equals only
the same call. A function with `@always_inline("builtin")` stands for its body there, so
`Array[Int, g(1)]` is `Array[Int, 3]` when `g(n)` returns `n + 2`
(`tests/sweep/builtin-inline/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The value `v` in a place of the type `t`: an integer of another type than `Int` is
converted. -/
def placedAs (t : Ty) (v : Expr) : Expr :=
  match t with
  | .num (.int k) => .call k.name [v]
  | _ => v

/-- Whether the type `t` is that of an integer, a flag or an index (#2505). -/
def plainNumber : Ty → Bool
  | .int | .bool | .num (.int _) => true
  | t => t == indexTy

/-- A parameter of an evaluated function with its value. That is a default value when `filled` holds: it is read
where the function stands, and not where the call does. -/
structure Given where
  name : Name
  value : Expr
  filled : Bool := false

/-- The value of each parameter in `ps`: what `args` give it by place or by name, or its
default value. A parameter in brackets that is a type, `.unknown`, has none. -/
def boundValues (ps : List (Name × Ty)) (defaults : List (Name × Expr)) (args : List BracketArg) :
    Option (List Given) := do
  let (plain, named) := args.partition (·.1.isNone)
  let rest := ps.drop plain.length
  guard (plain.length ≤ ps.length && named.all fun (x, _) => rest.any fun p => some p.1 == x)
  (ps.zipIdx.filter (·.1.2 != .unknown)).mapM fun ((x, t), i) => do
    let given := (plain[i]?).map (·.2) <|> named.lookup (some x)
    let v ← given <|> defaults.lookup x
    guard (plainNumber t)
    pure { name := x, value := placedAs t v, filled := given.isNone }

/-- The program as a call in it sees it: `names` are those in scope there, and `envs` has those around each
function inside another. -/
structure Sight where
  prog : Program
  envs : List (Name × Env) := []
  names : List (Name × Meaning) := []

/-- The function of the program that the name `f` of a call is. One inside another has a name of its own there. A
variable, a parameter or a constant of the name hides the function. -/
def Sight.function? (v : Sight) (f : Name) : Option Name :=
  match v.names.lookup f with
  | none => some f
  | some (.nested g) => some g
  | _ => none

/-- The struct of the program that the name `s` is, with its arguments in brackets. `Self` and a parameter may stand
for one. -/
def Sight.struct? (v : Sight) (s : Name) : Option (Name × List BracketArg) :=
  let written (s : Name) := match nameParts s with
    | some (s, [.brackets given]) => (s, given)
    | _ => (s, [])
  match v.names.lookup s with
  | none => some (written s)
  | some (.type (.struct x)) => some (written x)
  | _ => none

/-- What the body of the function `fd` sees: the names around it, and none of those around its call. -/
def Sight.inside (v : Sight) (fd : FunDecl) : Sight :=
  { v with names := ((v.envs.lookup fd.name).getD {}).names }

/-- The evaluated function that the call `f(…)`, `f[…](…)` or `S.f(…)` names, with the value of each of
its parameters. These and its result are integers or flags. -/
def evaluatedFunction? (v : Sight) : Expr → Option (FunDecl × List Given)
  | .call f args => match nameParts f with
    | some (g, [.brackets given]) => free g given args
    | _ => free f [] args
  | .callValue _ (.place (.index (.var f) i)) args => free f (indexArgs i) args
  | .callValue _ (.place (.index (.field p m) i)) args => member p m (indexArgs i) args
  | .method p m args => match nameParts m with
    | some (m, [.brackets given]) => member p m given args
    | _ => member p m [] args
  | _ => none
where
  /-- The static method `m` of the type `p`. -/
  member (p : Place) (m : Name) (given : List BracketArg) (args : List Expr) := do
    -- `Self.n` stands in the body for the parameter `n` of the type.
    let (s, ofType) ← match p with
      | .index (.var s) i => (v.struct? s).map fun (s, _) => (s, indexArgs i)
      | .var s => v.struct? s
      | _ => none
    let sd ← findStruct v.prog s
    let [(fd, k)] := sd.methods.zipIdx.filter (·.1.name == m) | none
    guard (sd.staticAt k)
    let (fd, values) ← fits (signatureKey (some s) m 0) fd given args
    let own ← boundValues (← numbersOf (paramsInBrackets v.prog s)) [] ofType
    pure (fd, own.map (fun g => { g with name := "Self." ++ g.name }) ++ values)
  /-- The function of the program named `f`. -/
  free (f : Name) (given : List BracketArg) (args : List Expr) := do
    let f ← v.function? f
    let [fd] := v.prog.funs.filter (·.name == f) | none
    fits f fd given args
  /-- The declaration `fd` of the name `key`, if it is evaluated. -/
  fits (key : Name) (fd : FunDecl) (given : List BracketArg) (args : List Expr) := do
    guard (isEvaluated v.prog key && plainNumber fd.result)
    let ps := paramsInBrackets v.prog key
    let typed ← numbersOf ps
    let brackets ← boundValues typed (ps.filterMap fun p => p.default.map (p.name, ·)) given
    let values ← boundValues (fd.params.map fun p => (p.name, p.ty)) ((v.prog.defaults.lookup key).getD []) (args.map splitKeyword)
    pure (fd, brackets ++ values)
  /-- The parameters `ps`, each with its type. -/
  numbersOf (ps : List CtParam) : Option (List (Name × Ty)) :=
    ps.mapM fun p => do
      let t ← match p.ty, p.bounds with
        | .unknown, ["Int"] => some .int
        | .unknown, ["Bool"] => some .bool
        | .unknown, [k] => match IntKind.ofName? k with
          | some k => some (.num (.int k))
          | none => if isTraitName v.prog k then some .unknown else none
        | t, _ => some t
      pure (p.name, t)

/-- The expression `e` of the body of an evaluated function, where the names `σ` stand for
their values, if it is made of operators, literals, conversions and calls of such functions. `fuel`
bounds the calls and the depth. -/
def evaluatedIn (v : Sight) : Nat → List (Name × Expr) → Expr → Option Expr
  | 0, _, _ => none
  | n + 1, σ, e =>
    let called : Option Expr := do
      let (fd, given) ← evaluatedFunction? v e
      let inner := v.inside fd
      let mut σ ← given.mapM fun g =>
        (g.name, ·) <$> if g.filled then evaluatedIn inner n [] g.value else evaluatedIn v n σ g.value
      let v := inner
      for s in fd.body.dropLast do
        let .decl x t (some e) := s | none
        match constName? x, evaluatedIn v n σ e with
        | some c, some e => σ := (c, placedAs t e) :: σ
        -- A constant may be a type, which has no value here.
        | some c, none => σ := σ.filter (·.1 != c)
        | none, e => σ := (x, placedAs t (← e)) :: σ
      let some (.ret (some e)) := fd.body.getLast? | none
      placedAs fd.result <$> evaluatedIn v n σ e
    called <|> match e with
    -- A call without arguments stands for a constant whose value is not known.
    | .int _ | .num _ | .bool _ | .call _ [] => some e
    | .place (.var x) => σ.lookup x
    | .place (.field (.var s) k) => σ.lookup (s ++ "." ++ k)
    | .unary op a => .unary op <$> evaluatedIn v n σ a
    | .binary op a b => .binary op <$> evaluatedIn v n σ a <*> evaluatedIn v n σ b
    | .method p "__mlir_index__" [] => do
      let e ← match p with
        | .deref _ e => some e
        | .var _ | .field (.var _) _ => some (.place p)
        | _ => none
      pure (.call machineIndexName [← evaluatedIn v n σ e])
    | .call f args =>
      if f == condCall || (IntKind.ofName? f).isSome then .call f <$> args.mapM (evaluatedIn v n σ)
      else knownMlir? (evaluatedIn v n σ) f args
    | _ => none

/-- The names that the expression `e` of the operators, conversions and arguments holds, each
standing for itself. -/
def namesIn : Nat → Expr → List (Name × Expr)
  | 0, _ => []
  | n + 1, e => match e with
    | .place (.var x) => [(x, e)]
    | .unary _ a => namesIn n a
    | .binary _ a b => namesIn n a ++ namesIn n b
    | .method (.var x) "__mlir_index__" [] => [(x, .place (.var x))]
    | .method (.deref _ e) "__mlir_index__" [] => namesIn n e
    | .call _ args | .method _ _ args => args.flatMap (namesIn n)
    | .callValue _ (.place (.index _ i)) args => (i :: args).flatMap (namesIn n)
    | _ => []

/-- The expression `e` with each call of an evaluated function, among operators, replaced by what its
body returns. -/
def evaluatedCalls (v : Sight) : Expr → Expr
  | .unary op a => .unary op (evaluatedCalls v a)
  | .binary op a b => .binary op (evaluatedCalls v a) (evaluatedCalls v b)
  | e => if (evaluatedFunction? v e).isNone then e else (evaluatedIn v 100 (namesIn 100 e) e).getD e

/-- What the scope `sc` sees of the program. -/
def sightOf (sc : Scope) : M Sight := do
  let st ← get
  pure { prog := st.source, envs := st.envs, names := sc.names }

/-- The expression `e`, in which each name of a function is already that of the program, with its calls of evaluated
functions replaced (`evaluatedCalls`). -/
def evaluatedOutside (e : Expr) : M Expr := do
  let st ← get
  pure (evaluatedCalls { prog := st.source, envs := st.envs } e)

/-- The claim that the condition `c`, which names nothing of compile-time
code any more, makes. A chain of comparisons claims each of them. -/
def conditionClaim (c : Expr) : M Claim := do pure (claimOf (← get).table (joinChains (← evaluatedOutside c)))

end MojoGrimoire.Comptime
