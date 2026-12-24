import MojoGrimoireProofsTest.Soundness.ListPrograms

/-!
A generator of programs with structs of numbers and truth values, for the test
that the elaboration ends every value once (`EndedPrograms`): fields read
through borrowed parameters, and new structs, built field by field, that are
passed to functions and to other structs. The checker rejects some.
-/

namespace MojoGrimoireTest.Soundness.StructPrograms

open MojoGrimoire.Core MojoGrimoireGen
open MojoGrimoireGen.Scalar (Ctx Var readable writable)
open ListPrograms (var someType)

/-- The place of the fields `fs` of the variable `x`. -/
def path (x : Name) (fs : List Name) : Place := fs.foldl .field (.var x)

/-- The fields of the structs of a program. -/
def fields : Name → List (Name × Ty)
  | "A" => [("x", .int), ("b", .bool)]
  | "B" => [("a", .struct "A"), ("k", .int)]
  | "C" => [("n", .int), ("q", .struct "B"), ("p", .struct "A"), ("f", .bool)]
  | _ => []

/-- The places in a struct `s` at `p`, with their types, itself first. -/
def parts (p : Place) (s : Name) : Nat → List (Place × Ty)
  | 0 => []
  | d + 1 => (p, .struct s) :: (fields s).flatMap fun (f, t) =>
    match t with | .struct s => parts (.field p f) s d | t => [(.field p f, t)]

/-- The functions that a program may define beside `main`, each of which may call those before it. -/
def signatures : List (Name × List Param × Ty) := [
  ("f", [⟨.read, "a", .int⟩, ⟨.owned, "b", .int⟩, ⟨.mutable, "c", .int⟩], .int),
  ("g", [⟨.read, "p", .struct "A"⟩], .int),
  ("h", [⟨.read, "q", .struct "B"⟩, ⟨.owned, "b", .bool⟩], .bool),
  ("i", [⟨.read, "p", .struct "A"⟩, ⟨.mutable, "m", .int⟩, ⟨.read, "r", .struct "C"⟩], .int)]

/-- What a statement can use: variables, the parts of the structs that are parameters, and functions. -/
structure Env where
  vars : Ctx := []
  parts : List (Place × Ty) := []
  fs : List Name := []

mutual

/-- An expression of the type `t`, a number or a truth value, at most `d` operators deep. -/
def value (env : Env) (t : Ty) : Nat → G Expr
  | 0 => do
    let ps := env.parts.filter (·.2 == t)
    if !ps.isEmpty && (← chance 1 2) then pure (.place (← pick (ps.map (·.1)) (.var ""))) else Scalar.genOf env.vars t 0
  | d + 1 => do
    let callees := signatures.filter fun (f, _, r) => env.fs.contains f && r == t
    let leaf := value env t 0
    let operator : G Expr := if t == .int then do
        pure (Scalar.arith (← pick [.add, .sub, .mul] .add) (← value env .int d) (← value env .int d))
      else weighted [
          (2, do pure (.binary (← pick [.lt, .gt, .eq, .le] .lt) (← value env .int d) (← value env .int d))),
          (3, do pure (.binary (← pick [.and, .or] .and) (← value env .bool d) (← value env .bool d))),
          (1, do pure (.unary .not (← value env .bool d)))]
        leaf
    weighted [
        (3, leaf), (4, operator),
        (if callees.isEmpty then 0 else 5, do
          let (f, ps, _) ← pick callees ("", [], .int)
          match ← arguments env false ps d with
          | some args => pure (.call f args)
          | none => leaf)]
      leaf
termination_by d => (d, 0, 0)

/-- The arguments of a call: a `mut` parameter gets a variable of its own, a struct a
place that holds one or a new one, which it must be as a field of another, `whole`. -/
def arguments (env : Env) (whole : Bool) (ps : List Param) (d : Nat) : G (Option (List Expr)) := match ps with
  | [] => pure (some [])
  | p :: ps => do
    let next (env : Env) (a : Expr) : G (Option (List Expr)) := do pure ((← arguments env whole ps d).map (a :: ·))
    if p.conv == .mutable then
      match ((writable env.vars).filter (·.ty == p.ty)).map (·.name) with
      | [] => pure none
      | xs => do
        let x ← pick xs ""
        next { env with vars := env.vars.filter (·.name != x) } (var x)
    else match p.ty with
      | .struct s => do
        let places := (env.parts.filter (·.2 == p.ty)).map (·.1)
        if !whole && !places.isEmpty && (← chance 1 2) then next env (.place (← pick places (.var ""))) else
        match d with
        | 0 => pure none
        | d + 1 => match ← construct env s d with
          | some e => next env e
          | none => pure none
      | t => do next env (← value env t d)
termination_by (d, 1, ps.length)

/-- A new struct `s`. -/
def construct (env : Env) (s : Name) (d : Nat) : G (Option Expr) := do
  pure ((← arguments env true ((fields s).map fun (f, t) => ⟨.read, f, t⟩) d).map (.call s))
termination_by (d, 2, 0)

end

/-- A statement with no block in it, and the variables after it. -/
def simple (env : Env) : G (List Stmt × Env) := do
  let plain := (writable env.vars).filter fun v => v.ty == .int || v.ty == .bool
  weighted [
      (4, do
        let t ← someType
        let x ← fresh "v"
        pure ([.decl x .unknown (some (← value env t 3))], { env with vars := ⟨x, t, true, false⟩ :: env.vars })),
      (if plain.isEmpty then 0 else 4, do
        let v ← pick plain ⟨"", .int, true, false⟩
        pure ([.assign (.var v.name) (← value env v.ty 3)], env)),
      (4, do pure ([.print (← (List.range (← between 1 3)).mapM fun _ => do value env (← someType) 3)], env)),
      (1, do
        let e ← value env (← someType) 3
        pure ([if e matches .call .. then .expr e else .print [e]], env))]
    (pure ([.pass], env))

mutual

/-- A statement with at most `n` levels of blocks, and the variables after it. -/
def statement (result : Option Ty) (env : Env) : Nat → G (List Stmt × Env)
  | 0 => simple env
  | n + 1 => weighted [
      (8, simple env),
      (2, do
        let c ← value env .bool 3
        let yes ← block result env n (← between 1 3)
        let no ← if ← chance 1 2 then block result env n (← between 1 3) else pure []
        pure ([.ifElse c yes no], env)),
      (1, do
        let k ← fresh "c"
        let body ← block result { env with vars := ⟨k, .int, true, true⟩ :: env.vars } n (← between 1 3)
        pure ([.decl k .int (some (.int 0)), .whileLoop (.binary .lt (var k) (.int (← between 1 3)))
          (.assign (.var k) (.binary .add (var k) (.int 1)) :: body)], env)),
      (1, do
        let c ← value env .bool 1
        let e ← result.mapM fun t => value env t 2
        pure ([.ifElse c [.ret e] []], env))]
    (simple env)
termination_by n => (n, 0, 0)

/-- A block of `len` statements. -/
def block (result : Option Ty) (env : Env) (n : Nat) : Nat → G (List Stmt)
  | 0 => pure []
  | len + 1 => do
    let (s, env) ← statement result env n
    pure (s ++ (← block result env n len))
termination_by len => (n, 1, len)

end

/-- What a function starts with. -/
def start (fs : List Name) (ps : List Param) : Env where
  vars := (ps.filter fun p => !(p.ty matches .struct _)).map fun p => ⟨p.name, p.ty, true, p.conv == .read⟩
  parts := ps.flatMap fun p => match p.ty with | .struct s => parts (.var p.name) s 3 | _ => []
  fs := fs

/-- A program of `main`, its structs and some of the functions of `signatures`. -/
def genProgram : G Program := do
  let fs := (← signatures.filterM fun _ => chance 2 3).map (·.1)
  let mut funs : List FunDecl := []
  let mut known : List Name := []
  for (f, ps, r) in signatures do
    if fs.contains f then
      let env := start known ps
      let body ← block (some r) env 2 (← between 1 4)
      funs := funs ++ [⟨f, ps, r, body ++ [.ret (some (← value env r 2))], none, .plain⟩]
      known := known ++ [f]
  let structs := ["A", "B", "C"].map fun s =>
    { name := s, fields := fields s, copying := .none, fieldwiseInit := true, init := none, deinit := none, methods := [] }
  let body ← block none { fs := known } 2 (← between 3 8)
  let all := funs ++ (mainProgram body).funs
  pure { mainProgram body with
    funs := all, structs, order := (structs.zipIdx.map fun (sd, i) => .struct i ((List.range sd.fields.length).map .field)) ++ (List.range all.length).map .func }

end MojoGrimoireTest.Soundness.StructPrograms
