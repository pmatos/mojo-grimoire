import MojoGrimoire.Elab.Strip
import MojoGrimoire.Interp.Eval
import MojoGrimoire.Soundness.Statement

/-!
Whether every end that a program writes meets a value, and no read follows an
end: a check of the programs of the fragments of scalar functions and of lists
of numbers and truth values, in the form that the elaborator gives them, with
the ends of their values written out (`drop`, `withDrops`). It follows the variables in scope in the order in which the
interpreter runs the program, and knows of each whether it surely holds a value
(`Held`). An end of a variable that may hold none, or a read of one, is
rejected; at a join of two ways a variable holds a value only if it does on
both. The interpreter reads some operands only once every operand is evaluated,
so the check does too (`Late`).

`run_alike` (`Soundness/Ended/Run.lean`) proves that a program which passes
runs as it does without its ends.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Elab

/-- What the check knows of a variable: whether it surely holds a value, and whether its type is a list. -/
structure Slot where
  full : Bool
  list : Bool := false
  deriving DecidableEq

/-- The variables in scope, innermost first. -/
abbrev Held := List (Name × Slot)

/-- Whether the variable `x` surely holds a value: none when no variable has that name. -/
def Held.full : Held → Name → Option Bool
  | [], _ => none
  | (y, c) :: h, x => if x == y then some c.full else Held.full h x

/-- Whether the type of the variable `x` is a list. -/
def Held.list : Held → Name → Bool
  | [], _ => false
  | (y, c) :: h, x => if x == y then c.list else Held.list h x

/-- A read of `x`, which must hold a value. -/
def read (x : Name) (h : Held) : Option Held := if h.full x == some true then some h else none

/-- The variable `x`, the innermost of that name, holds a value or none. -/
def set (x : Name) (b : Bool) : Held → Held
  | [] => []
  | (y, c) :: h => if x == y then (y, { c with full := b }) :: h else (y, c) :: set x b h

/-- The end of a place, which must be a variable that holds a value. -/
def drop (h : Held) (p : Place) : Option Held :=
  match p with | .var x => (read x h).map (set x false) | _ => none

/-- The ends of places, in turn. -/
def drops (ps : List Place) (h : Held) : Option Held := ps.foldlM drop h

/-- What surely holds in both of two states of the same variables. -/
def join (a b : Held) : Held := a.zipWith (fun (x, c) (_, d) => (x, ⟨c.full && d.full, c.list && d.list⟩)) b

/-- What holds after either of two ways, which have the same variables. -/
def joined (a b : Held) : Option Held := if a.map (·.1) = b.map (·.1) then some (join a b) else none

/-- What is left to read of an operand once every operand is evaluated. -/
structure Late where
  name : Name
  ends : List Place

/-- The late read of an operand and the ends after it. -/
def Late.load (l : Late) (h : Held) : Option Held := read l.name h >>= drops l.ends

/-- The late reads of operands, in turn. -/
def loads : List (Option Late) → Held → Option Held
  | [], h => some h
  | none :: ls, h => loads ls h
  | some l :: ls, h => l.load h >>= loads ls

/-- What a computation gives that needs nothing of the machine. -/
def given (x : EvalM Value) : Option Value :=
  match (x.run ⟨#[], #[], 0, .mk fun _ => [], none, [], none⟩).1 with | .ok v => some v | .error _ => none

/-- The value of an expression of literals and operators. -/
def literal : Expr → Option Value
  | .int k => some (.intLit k)
  | .bool b => some (.bool b)
  | .unary op a => (literal a).bind fun x => given (unary op x)
  | .binary op a b => if op == .and || op == .or then none else (literal a).bind fun x => (literal b).bind fun y =>
    given (binary op x y fun _ => constantExpr (.binary op a b))
  | _ => none

/-- Whether the test `c` may give `b`. -/
def mayGive (c : Expr) (b : Bool) : Bool := match literal c with
  | some (.bool t) => t == b
  | _ => true

/-- A callee that is only a name of the program or `print`. -/
def plainCallee (p : Program) (f : Name) : Bool :=
  (calleeStruct p f).isNone && (calleeMethod f).isNone && (calleeTurns f).1.isEmpty && f != "$try" &&
    (f != "$finally" && f != "$cases")

/-- An expression has a size, for the recursion of `logic`. -/
theorem pos (e : Expr) : 0 < sizeOf e := by cases e <;> simp +arith

/-- Whether `a` is a place with ends around it, which the elaborator never makes the first operand of `and` or `or`. -/
def bareEnds (a : Expr) : Bool := !(a matches .place _) && (stripExpr a) matches .place _

/-- The variables after `len` of a variable. -/
def lenOf (h : Held) : List Expr → Option Held
  | [.place (.var x)] => read x h
  | _ => none

/-- Whether `m` with `n` arguments is `append` or `pop`. -/
def listMethod (m : Name) (n : Nat) : Bool := m == "append" && n == 1 || m == "pop" && decide (n ≤ 1)

mutual

/-- The variables after the value of an expression, which reads and ends some. -/
def expr (p : Program) (h : Held) : Expr → Option Held
  | .int _ | .bool _ => some h
  | .place (.var x) => read x h
  | .place (.index (.var x) i) => if h.list x then expr p h i >>= read x else none
  | .list (.list _) es => written p h es >>= fun (h, ls) => loads ls h
  | .method (.var x) m args => method p h x m args [] []
  | .unary op a => if op matches .cast _ then none else expr p h a
  | .binary op a b =>
    if op == .and || op == .or then logic p h op a b [] [] else do
    let (h, x) ← operand p h a
    let (h, y) ← operand p h b
    if constantExpr (.binary op a b) != constantExpr (stripExpr (.binary op a b)) then none else
    loads [x, y] h
  | .call f args => call p h f args [] []
  | .withDrops (.binary op a b) pre early post =>
    if op == .and || op == .or then logic p h op a b pre (early ++ post) else do
    let (h, x) ← operand p h a
    let (h, y) ← operand p h b
    if constantExpr (.binary op a b) != constantExpr (stripExpr (.binary op a b)) then none else
    loads [x, y] h >>= drops (pre ++ early ++ post)
  | .withDrops (.call f args) pre early post => call p h f args pre (early ++ post)
  | .withDrops (.place (.var x)) pre early post =>
    if (Expr.withDrops (.place (.var x)) pre early post).movedVar?.isSome then none else
    drops pre h >>= read x >>= drops (early ++ post)
  | .withDrops (.method (.var x) m args) pre early post => method p h x m args pre (early ++ post)
  | .withDrops (.place (.index (.var x) i)) pre early post =>
    if h.list x then expr p h i >>= read x >>= drops pre >>= read x >>= drops (early ++ post) else none
  | .withDrops (.withDrops (.place (.var x)) a b c) pre early post =>
    expr p h (.withDrops (.place (.var x)) a b c) >>= drops (pre ++ early ++ post)
  | .withDrops (.withDrops (.place (.index (.var x) i)) a b c) pre early post =>
    expr p h (.withDrops (.place (.index (.var x) i)) a b c) >>= drops (pre ++ early ++ post)
  | .withDrops (.withDrops ..) .. => none
  | .withDrops e pre early post => expr p h e >>= drops (pre ++ early ++ post)
  | _ => none
termination_by e => (sizeOf e, 0)

/-- The variables after an operand, and what of it is read once every operand is
evaluated. -/
def operand (p : Program) (h : Held) : Expr → Option (Held × Option Late)
  | .place (.var x) => if (h.full x).isSome then some (h, some ⟨x, []⟩) else none
  | .place (.index (.var x) i) => (expr p h (.place (.index (.var x) i))).map (·, some ⟨x, []⟩)
  | .withDrops (.withDrops a [] [] d) [] [] (_ :: _) => match a, d with
    | .place (.var x), _ :: _ => if (h.full x).isSome then some (h, some ⟨x, d⟩) else none
    | .place (.index (.var x) i), _ :: _ => (expr p h (.place (.index (.var x) i))).map (·, some ⟨x, d⟩)
    | _, _ => none
  | .withDrops (.withDrops ..) .. => none
  | .withDrops (.place (.var x)) pre early post =>
    (expr p h (.withDrops (.place (.var x)) pre early post)).bind fun g => if g.full x == some false then some (g, none) else none
  | .withDrops (.place (.index (.var x) i)) pre early post =>
    (expr p h (.withDrops (.place (.index (.var x) i)) pre early post)).bind fun g =>
      if g.full x == some false then some (g, none) else none
  | .list .. | .withDrops (.list ..) .. => none
  | e => (expr p h e).map (·, none)
termination_by e => (sizeOf e, 1)

/-- The variables after `and` or `or`, whose ends `post` run at once when the first
operand decides. The first operand is no place with ends around it (`bareEnds`), and the second
one, which may not run, declares no temporary. -/
def logic (p : Program) (h : Held) (op : BinOp) (a b : Expr) (pre post : List Place) : Option Held :=
  if bareEnds a then none else do
  let (h, l) ← operand p h a
  let h ← loads [l] h
  let decided ← drops (post ++ pre) h
  if !(tempsIn b).isEmpty then none else
  if ((literal a).bind truthOf) == some (op == .or) then some decided else do
  let other ← drops pre h >>= fun h => expr p h b
  joined decided other
termination_by (sizeOf a + sizeOf b, 3)
decreasing_by all_goals (have := pos a; have := pos b; simp_wf; omega)

/-- The variables after a call: the values that it moves in are read first, then
the others. A `mut` argument is a variable that holds a value, passed once. -/
def call (p : Program) (h : Held) (f : Name) (args : List Expr) (pre post : List Place) : Option Held := do
  if !plainCallee p f || !(tempsList args).isEmpty then none else
  match findFun p f with
  | none => if f == "len" then lenOf h args >>= drops (pre ++ post) else if f != "print" then none else
    let (h, ls) ← written p h args
    loads ls h >>= drops (pre ++ post)
  | some fd =>
  let (h, ls, muts) ← arguments p h fd.params args
  let h ← loads (ls.map fun (own, l) => if own then l else none) h
  let h ← loads (ls.map fun (own, l) => if own then none else l) h
  let h ← drops pre h
  if muts.any (h.full · != some true) || !(decide muts.Nodup) then none else
  drops post h
termination_by (sizeOf args, 2)

/-- The variables after `append` or `pop` on the list `x`, in a program where no struct has a move initializer. -/
def method (p : Program) (h : Held) (x : Name) (m : Name) (args : List Expr) (pre post : List Place) : Option Held := do
  if ownsInits p false || !(tempsList args).isEmpty || !h.list x || !listMethod m args.length then none else
  let h ← read x h
  let (h, ls) ← written p h args
  loads ls h >>= drops pre >>= read x >>= drops post
termination_by (sizeOf args, 2)

/-- The operands of `print`, of a list method and of a literal. -/
def written (p : Program) (h : Held) : List Expr → Option (Held × List (Option Late))
  | [] => some (h, [])
  | a :: args => do
    let (h, l) ← operand p h a
    let (h, ls) ← written p h args
    some (h, l :: ls)
termination_by args => (sizeOf args, 1)

/-- The arguments of the parameters `ps`: what is read late, with whether its
parameter owns it, and the variables passed `mut`. -/
def arguments (p : Program) (h : Held) (ps : List Param) (args : List Expr) :
    Option (Held × List (Bool × Option Late) × List Name) :=
  match args with
  | [] => if ps.isEmpty then some (h, [], []) else none
  | a :: args => match ps with
    | [] => none
    | prm :: ps =>
      if prm.conv == .mutable then
        match a with
        | .place (.var x) => if (h.full x).isNone then none else
          (arguments p h ps args).map fun (h, ls, ms) => (h, (false, none) :: ls, x :: ms)
        | _ => none
      else do
        let (h, l) ← operand p h a
        let (h, ls, ms) ← arguments p h ps args
        some (h, (prm.conv == .owned, l) :: ls, ms)
termination_by (sizeOf args, 1)
end

/-- The state after a statement: none when no run gets there. -/
abbrev After := Option Held

/-- The state after either of two ways. -/
def joinAfter : After → After → Option After
  | none, b => some b | a, none => some a | some a, some b => (joined a b).map some

/-- The state once the variables declared since `h` are out of scope. -/
def leave (h : Held) (a : After) : After := a.map fun g => g.drop (g.length - h.length)

/-- The variables after a value that is assigned. Values that it reads where they
are, such as the old value of its target in `x = f(x)`, end around all of it. -/
def value (p : Program) (h : Held) : Expr → Option Held
  | .withDrops (.withDrops a [] [] []) pre early post => expr p h (.withDrops a [] [] []) >>= drops (pre ++ early ++ post)
  | e => expr p h e

/-- The variables after a value that is dropped at once, where a variable is not
even read. -/
def discard (p : Program) (h : Held) : Expr → Option Held
  | .place (.var x) => if (h.full x).isSome then some h else none
  | .withDrops (.place (.var x)) pre early post => if (h.full x).isSome then drops (pre ++ early ++ post) h else none
  | e => expr p h e

/-- Whether the `mut` parameters, `muts` among the parameters, hold values where a function ends. -/
def ends (muts : List Bool) (h : Held) : Bool :=
  (muts.zip (h.drop (h.length - muts.length))).all fun (m, _, c) => !m || c.full

/-- Whether a statement may declare `x` of the type `t`: a number, a truth
value or a list of them, under a name that means nothing else. -/
def declared (x : Name) (t : Ty) : Bool := x != "$frame" && x != "_" && !isTempName x && (t == .int || t == .bool || t == .list .int || t == .list .bool)

/-- What the check knows of a new variable of the type `t`. -/
def slot (b : Bool) (t : Ty) : Slot := ⟨b, t matches .list _⟩

mutual

/-- The variables after a statement of a function whose `mut` parameters `muts`
tells. A loop keeps the state in which each round starts. -/
def stmt (p : Program) (muts : List Bool) (h : Held) (s : Stmt) : Option After :=
  match s.unmade? with
  | some (y, e, _) => (discard p h e).bind fun g => match s with
    | .decl _ t _ => if declared y t then some (some ((y, slot false t) :: g)) else none
    | .assign .. => if (h.full y).isSome && !assignsSelf (.var y) (stripExpr e) then some (some (set y false g)) else none
    | _ => none
  | none => match s with
  | .pass => some (some h)
  | .decl x t none => if declared x t then some (some ((x, slot false t) :: h)) else none
  | .decl x t (some e) => if declared x t then (expr p h e).map fun h => some ((x, slot true t) :: h) else none
  | .assign (.var x) e =>
    if (h.full x).isSome && assignsSelf (.var x) e == assignsSelf (.var x) (stripExpr e) then
      (value p h e).map fun h => some (set x true h) else none
  | .assign (.index (.var x) i) e =>
    if h.list x && !ownsInits p false then (expr p h i >>= read x >>= fun h => value p h e >>= read x).map some else none
  | .expr (.place (.var x)) => if (h.full x).isSome then some (some h) else none
  | .expr e => (expr p h e).map some
  | .print args => (written p h args >>= fun (h, ls) => loads ls h).map some
  | .ret none => if ends muts h then some none else none
  | .ret (some e) => (expr p h e).bind fun h => if ends muts h then some none else none
  | .ifElse c a b => (expr p h c).bind fun h =>
    (if mayGive c true then block p muts h a else some none).bind fun x =>
    (if mayGive c false then block p muts h b else some none).bind fun y =>
    joinAfter (leave h x) (leave h y)
  | .whileLoop c body =>
    let round (h : Held) : Option (Held × After) := (expr p h c).bind fun g =>
      (if mayGive c true then block p muts g body else some none).map fun a => (g, leave h a)
    (round h).bind fun (_, a) =>
    (joinAfter (some h) a).bind fun head =>
    let head := head.getD h
    (round head).bind fun (g, a) =>
    if joinAfter (some head) a == some (some head) then some (if mayGive c false then some g else none) else none
  | .drop q => (drop h q).map some
  | .dropIfPresent (.var x) => if (h.full x).isSome then some (some (set x false h)) else none
  | _ => none

/-- The variables after the statements of a block. -/
def block (p : Program) (muts : List Bool) (h : Held) : List Stmt → Option After
  | [] => some (some h)
  | s :: rest => (stmt p muts h s).bind fun
    | none => some none
    | some h => block p muts h rest
end

/-- Whether every end in the function `fd` meets a value and no read follows one. -/
def function (p : Program) (fd : FunDecl) : Bool :=
  let muts := fd.params.map (·.conv == .mutable)
  fd.origin.isNone && fd.params.all (fun prm => scalarParam prm && prm.name != "$frame") &&
  match block p muts (fd.params.map fun prm => (prm.name, ⟨true, false⟩)) fd.body with
  | none => false
  | some none => true
  | some (some h) => ends muts h

/-- Whether every end in the functions of `p` meets a value and no read follows an end,
`main` takes no arguments and no struct has a copy initializer. -/
def program (p : Program) : Bool :=
  p.funs.all (function p) && (findFun p "main").all (·.params.isEmpty) && !ownsInits p true

end MojoGrimoire.Soundness.Ended
