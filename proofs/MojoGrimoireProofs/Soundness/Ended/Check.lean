import MojoGrimoireProofs.Soundness.Ended.Slots

/-!
Whether every end that a program writes meets a value, and no read follows an
end: a check of the programs of the fragments of scalar functions, of lists of
numbers and truth values, and of structs built field by field, in the form that
the elaborator gives them, with the ends of their values written out (`drop`,
`withDrops`). It follows the variables in scope in the order in which the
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
  | .place (.field q f) => if h.at (.field q f) == some (.leaf true) then some h else none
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
  | .withDrops (.withDrops ..) .. | .withDrops (.place _) .. => none
  | .withDrops e pre early post => expr p h e >>= drops (pre ++ early ++ post)
  | _ => none
termination_by e => (sizeOf e, 0)

/-- The variables after an operand, and what of it is read once every operand is
evaluated. -/
def operand (p : Program) (h : Held) : Expr → Option (Held × Option Late)
  | .place (.var x) => if (h.full x).isSome then some (h, some ⟨x, []⟩) else none
  | .place (.index (.var x) i) => (expr p h (.place (.index (.var x) i))).map (·, some ⟨x, []⟩)
  | .place (.field q f) => (expr p h (.place (.field q f))).map (·, some ⟨root q, []⟩)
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
parameter owns it, and the variables passed `mut`. A struct is a place that holds one, or a new one. -/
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
      else match prm.ty with
        | .struct s => if prm.conv != .read then none else do
          let h ← lend p h s a
          let (h, ls, ms) ← arguments p h ps args
          some (h, (false, none) :: ls, ms)
        | _ => do
          let (h, l) ← operand p h a
          let (h, ls, ms) ← arguments p h ps args
          some (h, (prm.conv == .owned, l) :: ls, ms)
termination_by (sizeOf args, 1)

/-- The variables after a value of the struct `s` that a call borrows: a place that holds one, or a new one. -/
def lend (p : Program) (h : Held) (s : Name) (a : Expr) : Option Held := match a with
  | .place q => if (h.at q).isSome && h.at q == structParts p s then some h else none
  | a => made p h s a
termination_by (sizeOf a, 2)

/-- The variables after a new value of the struct `s`. -/
def made (p : Program) (h : Held) (s : Name) : Expr → Option Held
  | .call f args => if f == s then construct p h s args [] [] else none
  | .withDrops (.call f args) pre early post => if f == s then construct p h s args pre (early ++ post) else none
  | _ => none
termination_by e => (sizeOf e, 1)

/-- The variables after a struct `s` is made field by field. -/
def construct (p : Program) (h : Held) (s : Name) (args : List Expr) (pre post : List Place) : Option Held := do
  if !(tempsList args).isEmpty || s.startsWith "#" || (calleeMethod s).isSome || ownsInits p false || (structParts p s).isNone then none else
  let sd ← plainStruct p s
  if sd.init.isSome then none else
  let (h, ls) ← fields p h sd.fields args
  loads ls h >>= drops pre >>= drops post
termination_by (sizeOf args, 2)

/-- The operands of the fields `fs` of a new struct. -/
def fields (p : Program) (h : Held) (fs : List (Name × Ty)) (args : List Expr) : Option (Held × List (Option Late)) :=
  match args with
  | [] => if fs.isEmpty then some (h, []) else none
  | a :: args => match fs with
    | [] => none
    | (_, t) :: fs => match t with
      | .struct s => do
        let h ← made p h s a
        let (h, ls) ← fields p h fs args
        some (h, none :: ls)
      | _ => do
        let (h, l) ← operand p h a
        let (h, ls) ← fields p h fs args
        some (h, l :: ls)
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
def slot (b : Bool) (t : Ty) : Slot := { full := b, list := t matches .list _ }

/-- What the check knows of a parameter where the function starts. -/
def param (p : Program) (prm : Param) : Option Slot :=
  if scalarParam prm then some { full := true } else match prm.ty with
    | .struct s => if prm.conv == .read then (structParts p s).map fun t => { full := false, parts := some t } else none
    | _ => none

/-- The variables where a function starts. -/
def params (p : Program) : List Param → Option Held
  | [] => some []
  | prm :: ps => if prm.name == "$frame" then none else (param p prm).bind fun c => (params p ps).map ((prm.name, c) :: ·)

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
  fd.origin.isNone && match (params p fd.params).bind fun h => block p muts h fd.body with
  | none => false
  | some none => true
  | some (some h) => ends muts h

/-- Whether every end in the functions of `p` meets a value and no read follows an end,
`main` takes no arguments and no struct has a copy initializer. -/
def program (p : Program) : Bool :=
  p.funs.all (function p) && (findFun p "main").all (·.params.isEmpty) && !ownsInits p true

end MojoGrimoire.Soundness.Ended
