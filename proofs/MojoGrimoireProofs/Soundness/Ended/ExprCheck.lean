import MojoGrimoireProofs.Soundness.Ended.Slots

/-!
The part of the check of a program's ends (`MojoGrimoireProofs.Soundness.Ended.Check`) that follows expressions:
what their evaluation reads and ends, in the order in which the interpreter does it.
-/

namespace MojoGrimoire.Soundness.Ended

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp MojoGrimoire.Elab

/-- What a computation gives that needs nothing of the machine. -/
def given (x : EvalM Value) : Option Value :=
  match (x.solo ⟨#[], #[], 0, .mk fun _ => [], none, [], none, {}, {}⟩).1 with | .ok v => some v | .error _ => none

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

/-- Whether `f` names no method and is not what `T(copy=x)` stands for. -/
def Named (f : Name) : Prop := calleeMethod f = none ∧ isCopyMaker f = false

/-- A callee that is only a name of the program or `print`. -/
def plainCallee (p : Program) (f : Name) : Bool :=
  (calleeStruct p f).isNone && ((calleeMethod f).isNone && !isCopyMaker f) && (calleeTurns f).1.isEmpty && f != "$try" &&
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
    if (Expr.withDrops (.place (.var x)) pre early post).moved?.isSome then none else
    drops pre h >>= read x >>= drops (early ++ post)
  | .withDrops (.method (.var x) m args) pre early post => method p h x m args pre (early ++ post)
  | .withDrops (.place (.index (.var x) i)) pre early post =>
    if h.list x then expr p h i >>= read x >>= drops pre >>= read x >>= drops (early ++ post) else none
  | .withDrops (.withDrops (.place (.var x)) a b c) pre early post =>
    if a.isEmpty && b.isEmpty && c.isEmpty && !early.isEmpty && post.isEmpty then none else
    expr p h (.withDrops (.place (.var x)) a b c) >>= drops (pre ++ early ++ post)
  | .withDrops (.withDrops (.place (.index (.var x) i)) a b c) pre early post =>
    if a.isEmpty && b.isEmpty && c.isEmpty && !early.isEmpty && post.isEmpty then none else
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

/-- The variables after a struct `s` is made, field by field or by its initializer, which a call runs. -/
def construct (p : Program) (h : Held) (s : Name) (args : List Expr) (pre post : List Place) : Option Held := do
  if !(tempsList args).isEmpty || s.startsWith "#" || ((calleeMethod s).isSome || isCopyMaker s) || ownsInits p false || (structParts p s).isNone then none else
  let sd ← plainStruct p s
  match sd.init with
  | none =>
    let (h, ls) ← fields p h sd.fields args
    loads ls h >>= drops pre >>= drops post
  | some fd =>
    if !(params p fd.params.tail).isSome then none else
    let (h, ls, muts) ← arguments p h fd.params.tail args
    let h ← loads (ls.map fun (own, l) => if own then l else none) h
    let h ← loads (ls.map fun (own, l) => if own then none else l) h
    let h ← drops pre h
    if muts.any (h.full · != some true) || !(decide muts.Nodup) then none else
    drops post h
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

end MojoGrimoire.Soundness.Ended
