import MojoGrimoireProofsTest.Soundness.ListPrograms
import MojoGrimoire.Parse.Infer
import MojoGrimoire.Check.Instantiate
import MojoGrimoire.Elab.Program

/-!
A generator of programs with structs of numbers and truth values, for the test
that the elaboration ends every value once (`EndedPrograms`): fields read
through borrowed parameters, new structs passed to functions and to other
structs, built field by field or by an initializer that fills, reads and
changes the fields of `self`. The checker rejects some.
-/

namespace MojoGrimoireTest.Soundness.StructPrograms

open MojoGrimoire MojoGrimoire.Core MojoGrimoireGen
open MojoGrimoireGen.Scalar (Ctx Var readable writable)
open ListPrograms (var someType)

/-- The place of the fields `fs` of the variable `x`. -/
def path (x : Name) (fs : List Name) : Place := fs.foldl .field (.var x)

/-- Whether the place `p` is a part of the variable `x`. -/
def rootIs (x : Name) : Place → Bool
  | .var y => x == y
  | .field p _ => rootIs x p
  | _ => false

/-- The fields of the structs of a program, of which `C` has an initializer. -/
def fields : Name → List (Name × Ty)
  | "A" => [("x", .int), ("b", .bool)]
  | "B" => [("a", .struct "A"), ("k", .int)]
  | "C" => [("n", .int), ("x", .int), ("p", .struct "A"), ("f", .bool)]
  | "D" => [("q", .struct "B"), ("c", .struct "C"), ("n", .int)]
  | _ => []

/-- What the construction of a struct takes. -/
def made : Name → List Param
  | "C" => [⟨.read, "k", .int⟩, ⟨.mutable, "m", .int⟩, ⟨.read, "o", .bool⟩, ⟨.read, "q", .struct "B"⟩]
  | s => (fields s).map fun (f, t) => ⟨.read, f, t⟩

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
  ("i", [⟨.read, "p", .struct "A"⟩, ⟨.mutable, "m", .int⟩, ⟨.read, "r", .struct "C"⟩], .int),
  ("j", [⟨.read, "s", .struct "D"⟩], .int)]

/-- What a statement can use: variables, parts of structs that hold values,
functions, and whether it is in an initializer, which makes no struct but its own. -/
structure Env where
  vars : Ctx := []
  parts : List (Place × Ty) := []
  fs : List Name := []
  inside : Bool := false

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
place that holds one or a new one, which it must be when the call builds a struct field by field, `plain`. -/
def arguments (env : Env) (plain : Bool) (ps : List Param) (d : Nat) : G (Option (List Expr)) := match ps with
  | [] => pure (some [])
  | p :: ps => do
    let next (env : Env) (a : Expr) : G (Option (List Expr)) := do pure ((← arguments env plain ps d).map (a :: ·))
    if p.conv == .mutable then
      match ((writable env.vars).filter (·.ty == p.ty)).map (·.name) with
      | [] => pure none
      | xs => do
        let x ← pick xs ""
        next { env with vars := env.vars.filter (·.name != x) } (var x)
    else match p.ty with
      | .struct s => do
        let places := (env.parts.filter (·.2 == p.ty)).map (·.1)
        if !plain && !places.isEmpty && (env.inside || (← chance 1 2)) then next env (.place (← pick places (.var ""))) else
        if env.inside then pure none else
        match d with
        | 0 => pure none
        | d + 1 => match ← construct env s d with
          | some e => next env e
          | none => pure none
      | t => do next env (← value env t d)
termination_by (d, 1, ps.length)

/-- A new struct `s`. -/
def construct (env : Env) (s : Name) (d : Nat) : G (Option Expr) := do
  pure ((← arguments env (s != "C") (made s) d).map (.call s))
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

/-- Statements that change what `self` holds, all of whose parts are full, at most `n` levels of blocks deep. -/
def changes (env : Env) (again : List Stmt) : Nat → Nat → G (List Stmt)
  | _, 0 => pure []
  | n, len + 1 => do
    let own := env.parts.filter fun (p, t) => (p matches .field ..) && rootIs "self" p && p != path "self" ["n"] && !(t matches .struct _)
    let assign : G (List Stmt) := do
      let (p, t) ← pick own (.var "", .int)
      pure [.assign p (← value env t 2)]
    let first ← weighted [
        (6, assign),
        (2, do pure [.assign (.var "m") (← value env .int 2)]),
        (if n == 0 then 0 else 2, match n with
          | 0 => pure []
          | n + 1 => do
            let no ← if ← chance 1 2 then changes env again n (← between 1 2) else pure []
            pure [.ifElse (← value env .bool 2) (← changes env again n (← between 1 3)) no]),
        (if n < 2 then 0 else 1, match n with
          | 0 => pure []
          | n + 1 => do
            pure [.assign (path "self" ["n"]) (.int 0), .whileLoop (.binary .lt (.place (path "self" ["n"])) (.int (← between 1 3)))
              (.assign (path "self" ["n"]) (.binary .add (.place (path "self" ["n"])) (.int 1)) :: (← changes env again (min n 0) (← between 1 3)))]),
        (1, do pure [.ifElse (← value env .bool 1) ((← assign) ++ [.ret none]) []]),
        (1, do pure [.ifElse (← value env .bool 1) again []])]
      assign
    pure (first ++ (← changes env again n len))
termination_by n len => (n, len)

/-- The body of the initializer of `C`: each part gets its first value, then some change. -/
def initializer (env : Env) : G (List Stmt) := do
  let own := parts (.var "self") "C" 3
  let atom (t : Ty) : G Expr := Scalar.genOf env.vars t 0
  let mut body : List Stmt := [.assign (path "self" ["p"]) (.call "A" [← atom .int, ← atom .bool])]
  let mut done := own.filter fun (p, _) => p == path "self" ["p", "x"] || p == path "self" ["p", "b"]
  let mut left := own.filter fun (p, t) => !(t matches .struct _) && !done.any (·.1 == p)
  for _ in List.range left.length do
    let (p, t) ← pick left (.var "", .int)
    left := left.filter (·.1 != p)
    let env' := { env with parts := done ++ env.parts }
    if ← chance 1 4 then
      body := body ++ [.ifElse (← value env' .bool 2) [.assign p (← value env' t 2)] [.assign p (← value env' t 2)]]
    else body := body ++ [.assign p (← value env' t 2)]
    done := (p, t) :: done
    if ← chance 1 5 then body := body ++ [.assign (.var "m") (← value { env with parts := done ++ env.parts } .int 2)]
  let again : List Stmt := [.ret (some (.call "C" [.int 0, var "m", .bool true, var "q"]))]
  let again := if ← chance 1 6 then [.ifElse (.binary .gt (var "k") (.int 2)) again []] else [.assign (.var "m") (.int 1)]
  let more ← changes { env with parts := done ++ env.parts } again 2 (← below 4)
  pure (body ++ more)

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
  let inner := if ← chance 1 2 then known.filter (fun f => f != "i" && f != "j") else []
  let struct (s : Name) (init : Option FunDecl) : StructDecl :=
    { name := s, fields := fields s, copying := .none, fieldwiseInit := init.isNone, init, deinit := none, methods := [] }
  let mut init : FunDecl := ⟨"__init__", ⟨.out, "self", .struct "C"⟩ :: made "C", .noneType, [], none, .plain⟩
  -- The first of some initializers that the elaboration leaves as it is, as the fragment asks.
  for _ in List.range 30 do
    let body ← initializer { start inner (made "C") with inside := true }
    let structs := [struct "A" none, struct "B" none, struct "C" (some { init with body }), struct "D" none]
    let trial := Parse.inferRaw { mainProgram [.pass] with funs := funs ++ (mainProgram [.pass]).funs, structs }
    if trial.structs.all fun sd => MojoGrimoire.Elab.elabStruct trial sd == sd then
      if (MojoGrimoire.Check.checkProgram trial).isOk then init := { init with body }; break
  let structs := [struct "A" none, struct "B" none, struct "C" (some init), struct "D" none]
  let body ← block none { fs := known } 2 (← between 3 8)
  let all := funs ++ (mainProgram body).funs
  let members (sd : StructDecl) : List Member := (List.range sd.fields.length).map .field ++ (if sd.init.isSome then [.init] else [])
  pure { mainProgram body with
    funs := all, structs, order := (structs.zipIdx.map fun (sd, i) => .struct i (members sd)) ++ (List.range all.length).map .func }

end MojoGrimoireTest.Soundness.StructPrograms
