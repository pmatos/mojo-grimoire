import MojoGrimoireProofs.Soundness.Ended.ExprCheck

/-!
Whether every end that a program writes meets a value, and no read follows an
end: a check of the programs of the fragments of scalar functions, of lists of
numbers and truth values, and of structs of such values, in the form that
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
  | .withDrops (.withDrops a [] [] []) pre early post =>
    if !early.isEmpty && post.isEmpty then none else expr p h (.withDrops a [] [] []) >>= drops (pre ++ early ++ post)
  | e => expr p h e

/-- The variables after a value that is dropped at once, where a variable is not
even read. -/
def discard (p : Program) (h : Held) : Expr → Option Held
  | .place (.var x) => if (h.full x).isSome then some h else none
  | .withDrops (.place (.var x)) pre early post => if (h.full x).isSome then drops (pre ++ early ++ post) h else none
  | e => expr p h e

/-- The variables after the statement that reads a value which no variable takes (`Stmt.unmade?`): one that is
dropped at once, or the result of a call, which dies as the call ends. -/
def unread (p : Program) (h : Held) : Stmt → Option Held
  | .discard e => discard p h e
  | .expr e => if stripExpr e matches .place _ then none else expr p h e
  | _ => none

/-- Whether a statement stores a value that `T(copy=x)` makes: one that no variable takes is `x` itself. -/
def storesCopy : Stmt → Bool
  | .decl _ _ (some e) | .assign _ e | .ret (some e) => e.copied?.isSome
  | _ => false

/-- What must hold where a function ends: a value in each `mut` parameter, `muts` among the parameters, and in every
part of the struct that an initializer makes, its first parameter. -/
structure Exit where
  muts : List Bool
  made : Option Parts := none

/-- Whether that holds. -/
def ends (e : Exit) (h : Held) : Bool :=
  let ps := h.drop (h.length - e.muts.length)
  ((e.muts.zip ps).all fun (m, _, c) => !m || c.full) && e.made.all fun t => ps.head?.any (·.2.parts == some t)

/-- Whether a statement may declare `x` of the type `t`: a number, a truth
value or a list of them, under a name that means nothing else. -/
def declared (x : Name) (t : Ty) : Bool := x != "$frame" && x != "_" && !isTempName x && (t == .int || t == .bool || t == .list .int || t == .list .bool)

/-- What the check knows of a new variable of the type `t`. -/
def slot (b : Bool) (t : Ty) : Slot := { full := b, list := t matches .list _ }

/-- The state once the place `q`, a part of the struct that an initializer makes, holds a value. Its parts were `t`. -/
def filled (q : Place) (t : Parts) (h : Held) : Option After :=
  if h.at q == some t && h.mine (root q) then some (some (changeAt h q (·.all true))) else none

mutual

/-- The variables after a statement of a function that ends as `x` says.
A loop keeps the state in which each round starts. -/
def stmt (p : Program) (muts : Exit) (h : Held) (s : Stmt) : Option After :=
  match s.unmade? with
  | some (.var y, r, _) => if storesCopy s then none else (unread p h r).bind fun g => match s with
    | .decl _ t _ => if declared y t then some (some ((y, slot false t) :: g)) else none
    | .assign _ e => if (h.full y).isSome && !assignsSelf (.var y) (stripExpr e) then some (some (set y false g)) else none
    | _ => none
  | some _ => none
  | none => match s with
  | .pass => some (some h)
  | .decl x t none => if declared x t then some (some ((x, slot false t) :: h)) else none
  | .decl x t (some e) => if declared x t then (expr p h e).map fun h => some ((x, slot true t) :: h) else none
  | .assign (.var x) e =>
    if (h.full x).isSome && assignsSelf (.var x) e == assignsSelf (.var x) (stripExpr e) then
      (value p h e).map fun h => some (set x true h) else none
  | .assign (.index (.var x) i) e =>
    if h.list x && !ownsInits p false then (expr p h i >>= read x >>= fun h => value p h e >>= read x).map some else none
  | .assign (.field q f) e => (h.at (.field q f)).bind fun t =>
    if !h.mine (root q) || ownsInits p false || !(t == t.all true || t == t.all false && t.solid) then none else
    match t with
    | .leaf full => if e == .place (.field q f) then
        if full && assignsSelf (.field q f) e then filled (.field q f) t h else none
      else if assignsSelf (.field q f) e || assignsSelf (.field q f) (stripExpr e) then none else
        (value p h e).bind (filled (.field q f) t)
    | t => t.struct?.bind fun s => if structParts p s != some (t.all true) then none else
      (made p h s e).bind (filled (.field q f) t)
  | .expr (.place (.var x)) => if (h.full x).isSome then some (some h) else none
  | .expr e => (expr p h e).map some
  | .print args => (written p h args >>= fun (h, ls) => loads ls h).map some
  | .ret none => if ends muts h then some none else none
  | .ret (some e) => if muts.made.isSome then none else (expr p h e).bind fun h => if ends muts h then some none else none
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
def block (p : Program) (muts : Exit) (h : Held) : List Stmt → Option After
  | [] => some (some h)
  | s :: rest => (stmt p muts h s).bind fun
    | none => some none
    | some h => block p muts h rest
end

/-- Whether every end in the function `fd` meets a value and no read follows one. A function that
gathers the arguments of a `*xs` is left out. -/
def function (p : Program) (fd : FunDecl) : Bool :=
  let muts := ⟨fd.params.map (·.conv == .mutable), none⟩
  fd.origin.isNone && !(isGather fd.name || isCopyMaker fd.name || isConstantMaker fd.name) && match (params p fd.params).bind fun h => block p muts h fd.body with
  | none => false
  | some none => true
  | some (some h) => ends muts h

/-- Whether no `return` in a block gives a value: in an initializer such a `return` stores it. -/
def bareReturns : List Stmt → Bool
  | [] => true
  | .ret (some _) :: _ | .refDecl .. :: _ => false
  | .ifElse _ a b :: rest => bareReturns a && bareReturns b && bareReturns rest
  | .whileLoop _ body :: rest => bareReturns body && bareReturns rest
  | _ :: rest => bareReturns rest

/-- The same of the initializer `fd` of the struct `sd`, which starts with no value in any field and
gives each one, none of which is a struct with no fields. An initializer with a parameter that no call here can fill is never called. -/
def initializer (p : Program) (sd : StructDecl) (fd : FunDecl) : Bool :=
  match fd.params, structParts p sd.name with
  | [], _ => false
  | self :: ps, some t => match params p ps with
    | none => true
    | some h =>
      let muts := ⟨false :: ps.map (·.conv == .mutable), some t⟩
      fd.origin.isNone && !(isGather fd.name || isCopyMaker fd.name || isConstantMaker fd.name) && t.solid && self.conv == .out && self.name == "self" && (self.ty matches .struct _) && bareReturns fd.body && bareReturns (stripBlock fd.body) &&
        match block p muts (("self", { full := false, parts := some (t.all false), mine := true }) :: h) fd.body with
        | none => false
        | some none => true
        | some (some h) => ends muts h
  | _ :: _, none => true

/-- Whether every end in the functions of `p` meets a value and no read follows an end,
`main` takes no arguments and no struct has a copy or a move initializer. -/
def program (p : Program) : Bool :=
  p.funs.all (function p) && p.structs.all (fun sd => sd.init.all (initializer p sd)) && (findFun p "main").all (·.params.isEmpty) && !ownsInits p true && !ownsInits p false

end MojoGrimoire.Soundness.Ended
