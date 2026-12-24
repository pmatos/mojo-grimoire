import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Comptime.Norm
import MojoGrimoire.Comptime.Scope

/-!
The value of an expression computed at compile time.

It is the value that the same expression has in a function of the program,
`def value() -> T: return e`, run by the rules of the running program. What
it prints is lost. A run that fails rejects the program
(`tests/sweep/comptime/README.md`).

A value then stands in the program as an expression that gives it: a literal
for a number, a `Bool` or a string, and a literal of its type for a list, an
array, a tuple or an `Optional`. A struct of the program stands as the
function `make` tells, since no call of its own initializers may give it: a
use of a constant runs no initializer.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Parse

/-- The variable that holds the value asked for. -/
def valueName : Name := "$value"

mutual
/-- The declaration of `valueName` in a statement: its type and what
initializes it. -/
def Stmt.valueDecl : Stmt → Option (Ty × Option Expr)
  | .decl x t e => if x == valueName then some (t, e) else none
  | .ifElse _ a b => Stmt.blockValueDecl a <|> Stmt.blockValueDecl b
  | .whileLoop _ body => Stmt.blockValueDecl body
  | _ => none

/-- The declaration of `valueName` in a block (`Stmt.valueDecl`). -/
def Stmt.blockValueDecl : List Stmt → Option (Ty × Option Expr)
  | [] => none
  | s :: rest => Stmt.valueDecl s <|> Stmt.blockValueDecl rest
end

/-- The type that the expression `e` has where the function `within` stands,
after the statements that `wrap` puts before it, with what inference makes
of it. The type `t` is expected of it, if it is known. Only the function that
declares `valueName` is inferred, beside the declarations of `prog`. -/
def typeWhere (prog : Program) (within : FunDecl) (wrap : List Stmt → List Stmt) (t : Ty) (e : Expr) :
    M (Option (Ty × Expr)) := do
  let r := (← get).ready.elim (ready prog) (·.follow prog)
  let (fd, r) := r.infer { within with name := valueName, origin := none, body := wrap [.decl valueName t (some e)] }
  modify fun st => { st with ready := some r }
  -- A conditional expression stands before the declaration, which then has no
  -- initializer.
  let some (t, e') := Stmt.blockValueDecl fd.body | return none
  pure (if t == .unknown then none else some (t, e'.getD e))

/-- The type `t` as a program writes it: a type of tuples or of optional
values is the application of the generic type again. -/
def writtenTy (t : Ty) : Ty :=
  match t with
  | .struct s =>
    if !isAppliedName s then t else
    let toks := (lex s).toOption.getD []
    match (annotation (10 * toks.length + 100)).run (textState s toks) with
    | .ok (t, _) => t
    | .error _ => t
  | t => t

/-- The names under which the steps of a value of tuples or optional ones
stand, in the order of the elements. -/
def elementValues (fs : List (Name × Value)) : List Value :=
  match fs with
  | [(f, .list es _)] => if f == heldField then es.toList else [.list es 0]
  | fs => fs.map (·.2)

/-- Expressions that give the values `vs`, whose types are `ts`, or the last
of them. -/
def reifyAll {m : Type → Type} [Monad m] (reify : Value → Ty → m Expr) :
    List Value → List Ty → m (List Expr)
  | [], _ => pure []
  | v :: vs, ts => do
    let e ← reify v (ts.headD .unknown)
    pure (e :: (← reifyAll reify vs (if ts.length > 1 then ts.tail else ts)))

/-- The expression that gives the value `v` of the type `t` where that type
is expected, `fuel` levels deep. `make` gives a value of a struct of the
program from its fields. -/
def reify (prog : Program) (make : Name → List (Name × Expr) → M Expr) : Nat → Value → Ty → M Expr
  | 0, _, _ => outside "a constant too deeply nested"
  | n + 1, v, t => match v, t with
    | .int k, _ | .intLit k, _ => pure (.int k)
    | .num x, _ => pure (.num x)
    | .bool b, _ => pure (.bool b)
    | .string s, _ => pure (.str s)
    | .none, _ => pure (.call noneCall [])
    | .fn f, _ => pure (.place (.var f))
    | .list es _, .list u | .list es _, .array u _ => do
      pure (.list t (← reifyAll (reify prog make n) es.toList [u]))
    | .struct s fs, t =>
      if isAppliedName s then do
        let ts := match tupleTypes? prog t, heldTy? prog t with
          | some ts, _ => ts
          | _, some u => [u]
          | _, _ => []
        pure (.list (writtenTy t) (← reifyAll (reify prog make n) (elementValues fs) ts))
      else do
        let some sd := findStruct prog s | outside s!"a constant of the type `{s}`"
        let es ← reifyAll (reify prog make n) (fs.map (·.2)) (sd.fields.map (·.2))
        make s ((fs.map (·.1)).zip es)
    | _, _ => outside "a constant of a type whose values no literal gives"

/-- The expression `e`, which gives a value where the type `t` is expected,
so that it has this type wherever it stands. -/
def typed (t : Ty) (e : Expr) : Expr :=
  match t, e with
  | .num k, .int n => .num (.ofInt k n)
  | .string, .str s => .call "String" [.str s]
  | _, e => e

/-- The fuel of a run at compile time. -/
def evalFuel : Nat := 1000000

/-- The functions `fds` of the program `prog`, and those that a run of the code
that names `names` may call, up to `fuel` calls deep. Nothing if the code names
a struct of the program. -/
def functionsRun (prog : Program) : Nat → List FunDecl → List Name → Option (List FunDecl)
  | 0, _, _ => none
  | fuel + 1, fds, names => do
    guard !(prog.structs.any fun sd => names.contains sd.name)
    let more := prog.funs.filter fun fd => names.contains fd.name && !fds.any (·.name == fd.name)
    if more.isEmpty then return fds
    functionsRun prog fuel (fds ++ more)
      (more.flatMap namesInSignature ++ programCallNames { structs := [], funs := more })

/-- The program whose function `valueName` returns `e`, of the type `u`, beside
the declarations of `prog`. If `e` runs no code that names a struct of `prog`,
only the functions that it runs are there. The others would only make a
difference to which error is first, so they are there if something is wrong. -/
def valueProgram (prog : Program) (e : Expr) (u : Ty) : Program :=
  let value : FunDecl := ⟨valueName, [], writtenTy u, [.ret (some e)], none, false⟩
  let main : FunDecl := ⟨"main", [], .noneType, [.discard (.call valueName [])], none, false⟩
  let among (structs : List StructDecl) (funs : List FunDecl) : Program := inferRaw { prog with
    structs, funs := funs.filter (·.name != "main") ++ [value, main], order := [] }
  let alone := do
    let names := namesInSignature value ++ programCallNames { structs := [], funs := [value] }
    let program := among [] (← functionsRun prog (prog.funs.length + 2) [] names)
    guard (checkedElaboration program).isOk
    pure program
  alone.getD (among prog.structs prog.funs)

/-- The value of the expression `e`, of which the type `t` is expected, in
the program `prog`, with its type. Its functions are read, and `e` holds
nothing left to look up. -/
def evaluate (prog : Program) (make : Name → List (Name × Expr) → M Expr) (sc : Scope) (t : Ty) (e : Expr) :
    M (Expr × Ty) := do
  let main (ss : List Stmt) (r : Ty) (f : Name) : FunDecl := ⟨f, [], r, ss, none, false⟩
  let some (u, e') ← typeWhere prog (main [] .noneType valueName) id t e
    | reject sc .failedEvaluation
  match e', t with
  | .int _, .unknown => return (e', u)
  | .num _, _ | .bool _, _ => if u matches .num _ | .bool then return (e', u)
  | .str _, .unknown => return (e', u)
  | .int _, .int => return (typed .int e', u)
  | _, _ => pure ()
  let program := valueProgram prog e u
  match checkedElaboration program with
  | .error r => throw (.rejected ⟨sc.within.name, r.error⟩)
  | .ok ir =>
    let ir := ir.indexed
    let some fd := findFun ir valueName | reject sc .failedEvaluation
    let machine : Machine := ⟨#[], #[], maxDepth, Thunk.mk fun _ => trivialStructs ir.structs, none, [], none, .ofStructs ir.structs ir.decorators⟩
    match (callFun ir evalFuel fd []).run machine with
    | (.ok (.value v), _) => return (typed u (← reify program make 100 v u), u)
    | (.ok (.ref _), _) => outside "a reference computed at compile time"
    | (.error (.outside what), _) => outside what
    | (.error (.error .outOfFuel), _) => outside "compile-time code that runs too long"
    | (.error _, _) => reject sc .failedEvaluation

end MojoGrimoire.Comptime
