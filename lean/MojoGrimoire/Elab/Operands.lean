import MojoGrimoire.Elab.Late

/-!
What an operation of an elaborated expression destroys (#191), for
`MojoGrimoire.Elab.Elaborate`. An operation uses directly the slots of the
places among its operands, by value or by reference, and those that a call
returning a reference points into; a subscript that Mojo reads late uses
the places among its getter's arguments until its getter is called
(`MojoGrimoire.Elab.Late`). Given the slots live once it is done, those it
uses by value and nowhere later die once its operands are read, and those
it uses by reference once it is done. A method call that takes `var self`
on `q^` consumes `q`, so nothing destroys it.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- What elaboration knows inside a function: the program, its slots, the
slots it owns in the order they die when several die at once, the types
of the variables declared so far, and the slots of its parameters among
those it owns, with their assigned parts. In the index of a place,
`indexOwned` makes the slots whose last use is the index die there,
before the place is read or assigned (#306, #377). In the elements of a
literal that initializes a value where it stands, `standing` builds each
literal among them in its turn, so that what it last uses dies then
(#1397). -/
structure Ctx where
  prog : Program
  sl : Slots
  owned : List Place
  env : TyEnv
  params : List Place
  indexOwned : Bool := false
  /-- The slots that the code after the statement assigns on every path. -/
  mustWrite : List Place := []
  standing : Bool := false

/-- The context in which the value `e` of a declaration, an assignment or a
`return` is elaborated: a literal of which a list or an array type is
expected builds the literals among its elements in their turn. -/
def Ctx.valueOf (ctx : Ctx) (e : Expr) : Ctx :=
  { ctx with standing := standingLiteral e }

@[simp] theorem Ctx.valueOf_sl (ctx : Ctx) (e : Expr) : (ctx.valueOf e).sl = ctx.sl := rfl

/-- The context `ctx` outside the elements of a literal that stands: an
operation among them builds its own literals once it reads them. -/
def Ctx.plain (ctx : Ctx) : Ctx :=
  if ctx.standing then { ctx with standing := false } else ctx

@[simp] theorem Ctx.plain_prog (ctx : Ctx) : ctx.plain.prog = ctx.prog := by
  unfold Ctx.plain; split <;> rfl
@[simp] theorem Ctx.plain_sl (ctx : Ctx) : ctx.plain.sl = ctx.sl := by
  unfold Ctx.plain; split <;> rfl
@[simp] theorem Ctx.plain_owned (ctx : Ctx) : ctx.plain.owned = ctx.owned := by
  unfold Ctx.plain; split <;> rfl
@[simp] theorem Ctx.plain_env (ctx : Ctx) : ctx.plain.env = ctx.env := by
  unfold Ctx.plain; split <;> rfl

/-- Outside the elements of a literal that stands, the context is itself. -/
theorem Ctx.plain_eq (ctx : Ctx) (h : ctx.standing = false) : ctx.plain = ctx := by
  simp [Ctx.plain, h]

/-- Whether the element `e` of a literal in the context `ctx` is a literal
built in its turn (`Ctx.standing`). -/
def Ctx.inTurn (ctx : Ctx) (e : Expr) : Bool :=
  ctx.standing && e matches .list ..

/-- The slot moved out by a method on a transferred receiver with `var self`.
With `partsOnly`, find the enclosing slot when the receiver is a proper part. -/
def consumedSlot (ctx : Ctx) (p : Place) (m : Name) (n : Nat) (partsOnly := false) : List Place :=
  let self := (placeTyOf ctx.prog ctx.env p).bind fun t =>
    (methodSig ctx.prog t m n).toOption.bind (·.self)
  match self.bind (consumedReceiver ·.conv p) with
  | some q => transferSlots ctx.sl q partsOnly
  | none => []

/-- The slots that a call's `var` arguments transfer, `q^`. Mojo moves
them once every argument has been read, after the late getters, so they are
not dropped with the arguments. With `partsOnly`, find the enclosing slot
when the argument transfers a proper part. -/
def transferredArgs (sl : Slots) (partsOnly := false) : List Param → List Expr → List Place
  | prm :: prms, a :: args =>
    union (match prm.conv, a with
      | .owned, .transfer p | .deinit, .transfer p => transferSlots sl p partsOnly
      | _, _ => []) (transferredArgs sl partsOnly prms args)
  | _, _ => []

/-- The slots that the elements `es` of a literal of the type `t` transfer
into it, taken once every element is read, as a call takes what its `var`
arguments transfer (`transferredArgs`). -/
def literalMoved (ctx : Ctx) (t : Ty) (es : List Expr) : List Place :=
  transferredArgs ctx.sl false (es.map fun _ => ⟨.owned, "", t⟩) es

mutual
/-- The slots that method calls in `e` consume, or whose proper parts they
consume when `partsOnly` holds. Calls in index expressions count too. -/
def consumedIn (ctx : Ctx) (e : Expr) (partsOnly := false) : List Place :=
  match e with
  | .method p m args => union (consumedSlot ctx p m args.length partsOnly)
      (union (consumedIndex ctx p partsOnly) (consumedList ctx args partsOnly))
  | .call _ args | .list _ args | .listInit _ args => consumedList ctx args partsOnly
  | .callValue _ c args => union (consumedIn ctx c partsOnly) (consumedList ctx args partsOnly)
  | .binary _ a b => union (consumedIn ctx a partsOnly) (consumedIn ctx b partsOnly)
  | .unary _ a | .withDrops a _ _ _ | .temp _ a => consumedIn ctx a partsOnly
  | .place p | .transfer p | .copy p => consumedIndex ctx p partsOnly
  | _ => []

/-- The slots of consuming method calls among the arguments `es`. -/
def consumedList (ctx : Ctx) (es : List Expr) (partsOnly := false) : List Place :=
  match es with
  | [] => []
  | e :: es => union (consumedIn ctx e partsOnly) (consumedList ctx es partsOnly)

/-- The slots of consuming method calls in the indices of `p`. -/
def consumedIndex (ctx : Ctx) (p : Place) (partsOnly := false) : List Place :=
  match p with
  | .var _ => []
  | .field q _ | .transferred q => consumedIndex ctx q partsOnly
  | .deref _ e => consumedIn ctx e partsOnly
  | .index q i => union (consumedIndex ctx q partsOnly) (consumedIn ctx i partsOnly)
end

/-- The slots from which an expression transfers a whole value or a part,
including calls on consuming receivers. Used where a place's indices are
read without elaborating them as operands. -/
def transferredIn (ctx : Ctx) (e : Expr) : List Place :=
  union (union (moves ctx.sl e) (moves ctx.sl e true))
    (union (consumedIn ctx e) (consumedIn ctx e true))

/-- The slots whose fields the statement moves out, by a transfer or a
consuming method. Cleanup may find the slot entirely empty. A transferred
field with a slot of its own can empty an enclosing assigned part too
when it was the only field refilled after a whole move (#145). -/
def partlyMoved (ctx : Ctx) (s : Stmt) : List Place :=
  let methods := match s with
    | .decl _ _ (some e) | .refDecl _ e | .expr e | .discard e => consumedIn ctx e true
    | .assign p e => union (consumedIndex ctx p true) (consumedIn ctx e true)
    | .print args => consumedList ctx args true
    | _ => []
  let moved := union (movesStmt ctx.sl s true) methods
  if moved.isEmpty then [] else
    union moved (ctx.sl.parts.filter fun owner => moved.any (belowPlace owner ·))

/-- The slots that the operand `e`, neither a place, a literal of type
`Int` nor a subscript read late, uses directly, with whether it is passed
by value `m` (`directOf`). -/
def locOperand (ctx : Ctx) (e : Expr) (m : Bool) : List Place × Bool :=
  let ls := locSlots ctx.prog ctx.sl ctx.env e
  (if m then ctx.owned.filter (ls.contains ·) else ls, m)

/-- The arguments `args` of the late getter `f` that it reads when it is
called: all but those that it builds in its turn into a value of its own
(`ArgTurn.built`), which read their places then. A late getter that it
calls in its turn and that returns a reference (`ArgTurn.referenced`)
stays: the getter reads through that reference. -/
def lateArgs (prog : Program) (f : Name) (args : List Expr) : List Expr :=
  if !args.any (builtShape prog) then args else
  let prms := ((findCallee prog f).map (·.params)).getD []
  args.zipIdx.filterMap fun (a, i) => if builtTurn prog f prms[i]? a then none else some a

/-- `lateArgs` leaves out exactly the arguments built in their turn
(`argTurns`): it looks up the getter's parameters only when an argument
has the shape of one (`builtShape`). -/
theorem lateArgs_eq (prog : Program) (f : Name) (args : List Expr) :
    lateArgs prog f args =
      (args.zip (argTurns prog f args)).filterMap fun (a, t) => if t == .built then none else some a := by
  have h : ∀ (prms : List Param) (n : Nat),
      (args.zip (args.zipIdx n |>.map fun (a, i) => argTurn prog f prms[i]? a)).filterMap
          (fun (a, t) => if t == .built then none else some a) =
        (args.zipIdx n).filterMap fun (a, i) => if builtTurn prog f prms[i]? a then none else some a := by
    intro prms
    induction args with
    | nil => intro n; rfl
    | cons a as ih => intro n; simp [List.zipIdx_cons, List.filterMap_cons, ih, builtTurn_eq]
  have hnone : (args.any (builtShape prog)) = false → ∀ (prms : List Param) (n : Nat),
      (args.zipIdx n).filterMap (fun (a, i) => if builtTurn prog f prms[i]? a then none else some a) = args := by
    clear h
    intro hn prms
    induction args with
    | nil => intro n; rfl
    | cons a as ih =>
      intro n
      simp only [List.any_cons, Bool.or_eq_false_iff] at hn
      have hf : builtTurn prog f prms[n]? a = false := by simp [builtTurn, hn.1]
      simp only [List.zipIdx_cons, List.filterMap_cons, hf, ih hn.2 (n + 1)]
      rfl
  unfold lateArgs argTurns
  rw [h]
  cases hb : args.any (builtShape prog)
  · simp [hnone hb]
  · rfl

/-- The slots that the element `e` of a literal reads once every operand of
its operation is evaluated (`literalReads`): a place uses its slot, whose
indices were read when it was evaluated, a call that returns a reference
those it points into, a subscript read late those of its getter's
arguments, which the getter reads then, an element of an `Int` read late
its base and what its index reads (`argSlots`), and a transfer the place
that it moves. One whose getter returns a reference uses both. -/
def loadPlaces (ctx : Ctx) (e : Expr) : List Place :=
  match e with
  | .place p | .transfer p => ctx.sl.of p
  | .call f args | .withDrops (.call f args) _ _ _ =>
    let index := if lateGetter ctx.prog f then placeSlots ctx.prog ctx.sl ctx.env (lateArgs ctx.prog f args)
      else []
    if lateValue ctx.prog (.call f args) then index
    else union index (locSlots ctx.prog ctx.sl ctx.env (.call f args))
  | .withDrops (.place (.index _ _)) _ _ _ => argSlots ctx.prog ctx.sl ctx.env e
  | _ => []

mutual
/-- The elements that the literal `e` holds, those of the literals among
them in their stead, at any depth (#308); any other expression is its own. -/
def leaves : Expr → List Expr
  | .list _ es => leavesList es
  | e => [e]

/-- The elements that `es` hold, in order (`leaves`). -/
def leavesList : List Expr → List Expr
  | [] => []
  | e :: es => leaves e ++ leavesList es
end

/-- The slots that the literal operand `e` reads once every operand of its
operation is evaluated, its elements' places read then. -/
def literalReads (ctx : Ctx) : Expr → List Place
  | .list _ es => ((leavesList es).map (loadPlaces ctx)).flatten
  | _ => []

/-- The slots that the operand `e` uses directly, with whether it is passed
by value `m`. A literal `[e]` of type `Int` uses those of `e`, read by
value: a place uses its slot, and its indices were read when it was
evaluated; any other operand is an operation of its own, which destroys
what it last uses. A call that returns a reference also uses the slots it
points into: passed by reference, they live until the operation is done;
passed by value, until the operands are read, since Mojo reads the
reference then, and those the function owns die then in the order of
`owned`. A subscript that Mojo reads late and whose getter returns a value
uses the places among its getter's arguments, read by value: the getter is
called once the operands are read. So does an element of an `Int` read late
its base and the places of its index. One whose getter returns a reference
uses what the reference points into, as a call that returns one does; its
getter destroys what else it last uses right after it (#191). -/
def directOf (ctx : Ctx) (e : Expr) (m : Bool) : List Place × Bool :=
  match e with
  | .place p =>
    let slots := ctx.sl.of p
    (if m && slots.length > 1 then ctx.owned.filter slots.contains else slots, m)
  | .list .int [x] => directOf ctx x true
  | e =>
    match e with
    | .call f args =>
      if lateValue ctx.prog e then (placeSlots ctx.prog ctx.sl ctx.env (lateArgs ctx.prog f args), true)
      else locOperand ctx e m
    | .withDrops (.place (.index _ _)) _ _ _ => (argSlots ctx.prog ctx.sl ctx.env e, true)
    | e => locOperand ctx e m

/-- The receiver `p` of a call of the method `m` as an operand, read by
value when `byValue` holds (`directOf`): none when the call does not
evaluate it (`receiverEvaluated`). -/
def receiverOperand (ctx : Ctx) (p : Place) (m : Name) (byValue : Bool) : List Place × Bool :=
  if receiverEvaluated p m then directOf ctx (.place p) byValue else ([], false)

/-- What the operand `e`, read once it is done, keeps alive until then: what
a call's reference points into, and for a subscript read late only that,
since its getter destroys what else it last uses (#191). A literal gives a
value, not a reference, so it keeps nothing alive: its element places are
read once the operands are, not before. -/
def opKeep (ctx : Ctx) (e : Expr) : List Place :=
  (if isGetter ctx.prog e then locOperand ctx e true else directOf ctx e true).1

/-- The direct uses of the operands `es`, passed by value as `ms` says. A
subscript read late that gives a value has none: its getter destroys what
it last uses (`lateValue`). -/
def directArgs (ctx : Ctx) : List Expr → List Bool → List (List Place × Bool)
  | [], _ => []
  | e@(.temp _ (.list .int [inner])) :: es, ms =>
    directOf ctx inner true :: directOf ctx e (ms.headD false) :: directArgs ctx es ms.tail
  | e :: es, ms =>
    (if lateValue ctx.prog e then ([], true) else directOf ctx e (ms.headD false)) ::
      directArgs ctx es ms.tail

/-- The slots that the operands `es`, read by reference, use directly; for
a subscript read late, the places among its getter's arguments, which live
until its getter is called, but those of an argument that it builds in its
turn into a value of its own (`lateArgs`), which reads them then. -/
def placeUses (ctx : Ctx) : List Expr → List Place
  | [] => []
  | e :: es =>
    let own := match e with
      | .call f args => if lateGetter ctx.prog f then
          placeSlots ctx.prog ctx.sl ctx.env (lateArgs ctx.prog f args) else []
      | _ => []
    union (union own (directOf ctx e false).1) (placeUses ctx es)

/-- Whether the operand `e` is a literal whose load-time drops are its
own, a literal `[e]` of one `Int`, which is the value of `e`, excepted. -/
def wrapLiteral : Expr → Bool
  | .list .int [_] => false
  | .list .. => true
  | _ => false

/-- The values that an operation destroys, given the direct uses of its
operands, `direct`, and the slots live once it is done, `after`: those read
by value die once the operands are read, in the order in which they are read
last, and those used by reference once it is done, in the order of `owned`.
Also the slots live once every operand is evaluated. -/
def opDrops (owned : List Place) (direct : List (List Place × Bool)) (after : List Place) :
    List Place × List Place × List Place :=
  let byRef := (direct.filter (!·.2)).foldl (fun acc d => union acc d.1) []
  let byVal := (direct.filter (·.2)).foldl (fun acc d => union (diff acc d.1) d.1) []
  let atLoad := union after byRef
  (outerOnly (byVal.filter fun x => owned.contains x && !atLoad.contains x),
   outerOnly (owned.filter fun x => byRef.contains x && !after.contains x),
   union atLoad byVal)

/-- The values `post` that die once an operation is done, split into the
parameters, which die before the temporaries that a call borrows, and the
local variables, which die after them (#407). An assigned part of a
parameter is a parameter here, a field of `self` in `__init__` among them
(#453). -/
def splitPost (ctx : Ctx) (post : List Place) : List Place × List Place :=
  post.partition ctx.params.contains

/-- The operation `e`, destroying `pre` once its operands are read, and
`early` then `post` once it is done; `e` itself when it destroys
nothing. -/
def withDropsOf (e : Expr) (pre early post : List Place) : Expr :=
  if pre.isEmpty && early.isEmpty && post.isEmpty then e else .withDrops e pre early post

/-- A place read's wrapping with no releases is the read itself. -/
theorem withDropsOf_empty {e : Expr} {pre : List Place} (h : pre = []) :
    withDropsOf e pre [] [] = e := by
  subst h; rfl

/-- A place read's wrapping whose releases are not empty is a single
wrapper. -/
theorem withDropsOf_nonempty {e : Expr} {pre : List Place} (h : pre.isEmpty = false) :
    withDropsOf e pre [] [] = .withDrops e pre [] [] := by
  unfold withDropsOf
  rw [h]; rfl

/-- An elaboration, `out`, of an expression or of a list of operands, with
the slots that the input uses, `uses`, and those that `out` destroys,
`dropped`: `elabExpr_uses` and `elabExpr_dropped` show that they are
`uses` and `droppedIn`. `transferred` holds each slot from which the input may
transfer a whole value or a part, including a consuming method receiver. -/
structure Elaborated (α : Type) where
  out : α
  uses : List Place
  dropped : List Place
  transferred : List Place

/-- The elaborated operation `e`, which uses `u`, destroys `pre` once its
operands are read and `early` then `post` once it is done, and whose
operands destroy `inner`. The inputs may transfer from `moved`. -/
def Elaborated.op (e : Expr) (u pre early post inner moved : List Place) : Elaborated Expr :=
  ⟨withDropsOf e pre early post, u, pre ++ early ++ post ++ inner, moved⟩

/-- The elaborated operation `e`, made from `src`, which uses `u`, destroys
`pre` once its operands are read and `post` once it is done, and whose
operands destroy `inner`. The parameters among `post` die before the
temporaries that a call borrows, even at the top of a statement, `top`;
the local variables die after them, or with the statement's other values
at its top (`splitPost`, #407), but the hidden variables of the
temporaries made in its operands, which die with the temporaries that a
call borrows (#199). So do, at the top, the parameters that a reference it
returns may point into, which the statement reads once the operation is
done: the statement destroys them after its other values (#422). In a
place's index (`indexOwned`) the local variables die once the index is read
instead, before the place. -/
def Elaborated.opAt (ctx : Ctx) (top : Bool) (src e : Expr) (u pre post inner moved : List Place) :
    Elaborated Expr :=
  let s := splitPost ctx (if top then diff post (locSlots ctx.prog ctx.sl ctx.env src) else post)
  .op e u pre s.1 (if top then s.2.filter fun q =>
    (tempsIn e).contains q || (ctx.indexOwned && ctx.owned.contains q) else s.2) inner moved

end MojoGrimoire.Elab
