import MojoGrimoire.Check.MayRaise
import MojoGrimoire.Check.OwnedEnds
import MojoGrimoire.Check.Program
import MojoGrimoire.Check.SplitParts
import MojoGrimoire.Elab.Program

/-!
Values that must be destroyed by a call (#2051).

A value whose type lacks `Deinitable` is never destroyed by Mojo itself: a
type parameter whose bound does not give it (#1333), a struct that opts out of
it with `not Deinitable`, and a type that holds one of these
(`MojoGrimoire.Check.lacksBound`). The program must consume it on every way
that leaves it, by a method with `deinit self` or a move to a new owner. A
body is rejected, `missingExplicitDestruction`, when Mojo would destroy such a
value anywhere in it.

Elaboration says where that is (`MojoGrimoire.Elab`). The explicit body, with
the ways out of each call that may raise as branches of their own
(`edgedProgram`), is checked once more in the flow phase, up to the stage that
looks at what dies (`Stage.deaths`, `checkDeath`). Before that a walk finds the
values that no variable holds (`abandonedBlock`): one that is lent to a call,
an operator, `print` or a condition, or that a statement discards, dies after
it; and the arguments of a call made before a later one that raises die with
the error.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core MojoGrimoire.Elab

/-- These walks retain just the types. Building a new slot index at each
statement would traverse the growing environment and discard the result. -/
def edgeEnv (prog : Program) (env : TyEnv) : Stmt → TyEnv
  | .decl x t _ => (x, t) :: env
  | .refDecl x e =>
    let t := (refSlots prog (slotsOf [] [] []) env e).2
    (t.map (x, ·)).toList ++ env
  | _ => env

theorem edgeEnv_eq (prog : Program) (env : TyEnv) (s : Stmt) :
    edgeEnv prog env s = (scopeAfter prog (slotsOf [] [] []) env s).2 := by
  cases s <;> rfl


/-- Whether some value of the program may lack `Deinitable`: only then does a
body need this check. -/
def anyExplicit (prog : Program) : Bool :=
  prog.structs.any fun sd => (!sd.trait || sd.methods.length > sd.required.length) && lacksBound prog (.struct sd.name) "Deinitable"

/-- The drops `ds` of a way out, with what `spared` picks as moved out: its
value does not die there. -/
def spareDrops (spared : Place → Bool) (ds : List Stmt) : List Stmt :=
  ds.map fun s => match dropOf s with
    | some p => if spared p then .dropIfPresent (.transferred p) else s
    | none => s

/-- The way out of the statement `s` that raises after it, as `after` says, or
before it, with the drops `ds`: once the new value is stored, what holds it is
not there yet on that way, and before that only what the store replaces dies,
since the operands of `s` may have moved. -/
def wayOut (s : Stmt) (after : Bool) (ds : List Stmt) : Stmt :=
  let stored (p : Place) : Bool := (filled s).any (placeOverlaps p)
  .ifElse (.binary .eq (.num (.bool true)) (.num (.bool true)))
    (spareDrops (fun p => stored p == after) (ds.filter (dropOf · |>.isSome)) ++
      [.expr (.call "$raise" [.call "Error" [.str ""]])]) []

mutual
/-- Whether each way through the statement `s` leads to code that is not read. -/
def leadsUnread : Stmt → Bool
  | .whileLoop (.bool true) [] => true
  | .ifElse _ a b => endsUnread a && endsUnread b
  | _ => false

/-- Whether each way through the block leads to code that is not read
(`MojoGrimoire.Comptime.stubBody`): what dies in it says nothing about the
values of the program. -/
def endsUnread : List Stmt → Bool
  | [] => false
  | s :: rest => leadsUnread s || endsUnread rest
end

mutual
/-- The statement `s` with the ways out in its blocks as the checks of the
language accept them (`openBlock`). -/
def openEdges (prog : Program) (env : TyEnv) (dying : List Stmt) (s : Stmt) : Stmt :=
  match s with
  | .ifElse c a b =>
    let inner := if c == .call "$try" [] || c == .call "$finally" [] then [] else dying
    .ifElse c (openBlock prog env inner (.expr c) a) (openBlock prog env dying (.expr c) b)
  | .whileLoop c b => .whileLoop c (openBlock prog env dying (.expr c) b)
  | s => s

/-- The block `b` after the statement `last`, and the drops that follow it, with each way out of a statement
that raises (`stmtRaisesIn`) as a branch that the checks of the language
accept (`wayOut`), and with no branch after one that only looks as if it did.
The drops `dying` are those of the function's `out` parameter, which an error
that leaves the function destroys. The drops of a block that is not read
(`endsUnread`) are left out. -/
def openBlock (prog : Program) (env : TyEnv) (dying : List Stmt) (last : Stmt) (b : List Stmt) : List Stmt :=
  match b with
  | [] => []
  | .ifElse c a b :: rest =>
    match edgeOf c with
    | some after =>
      let s := if after then last else rest.headD .pass
      (if stmtRaisesIn prog env s then [wayOut s after (dying ++ a)] else []) ++
        b ++ openBlock prog env dying last rest
    | none => openEdges prog env dying (.ifElse c a b) :: openBlock prog env dying .pass rest
  | s :: rest =>
    if (dropOf s).isSome && endsUnread rest then openBlock prog env dying last rest else
    (if s matches .expr (.call "$raise" _) | .expr (.withDrops (.call "$raise" _) ..) then dying else []) ++
      openEdges prog env dying s :: openBlock prog (edgeEnv prog env s) dying
        (if (dropOf s).isSome then last else s) rest
end

/-- The explicit form of the program `prog` in which each statement that may
raise is followed, and where it assigns or returns preceded, by a branch that
raises (`edgeBlock`), with what dies on that way at its start. A variable
moved out at its last use is read as the transfer it is (`unmoveProgram`). -/
def edgedProgram (prog : Program) : Program :=
  let edged (fd : FunDecl) := { fd with body := edgeBlock prog fd.body }
  unmoveProgram (elabProgram { prog with
    funs := prog.funs.map edged
    structs := prog.structs.map fun sd =>
      { sd with init := sd.init.map edged, methods := sd.methods.map edged } })

/-- The variable of the place `p` when its value would have to be destroyed by
a call: its type lacks `Deinitable`. -/
def explicitPlace (prog : Program) (env : TyEnv) (p : Place) : Option Name :=
  if (placeTyOf prog env p).any (lacksBound prog · "Deinitable") then some (splitPlace p).1 else none

/-- The type of the new value that `e` makes, when it makes one: none for a
place, and for a call that gives a reference. -/
def madeTy (prog : Program) (env : TyEnv) : Expr → Option Ty
  | .place _ => none
  | .withDrops e .. | .temp _ e => madeTy prog env e
  | .callValue (.fn _ r _) .. => some r
  | .binary op a _ => (operatorSig prog env (binaryMethod op) a).map (·.result)
  | .unary op a => (operatorSig prog env (unaryMethod op) a).map (·.result)
  | e => if (refCallee prog env e).any (·.1.origin.isSome) then none else valueTy prog env e

/-- Whether `e` makes a new value that must be destroyed by a call. -/
def explicitValue (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  (madeTy prog env e).any (lacksBound prog · "Deinitable")

/-- Whether a parameter of the convention `c` takes its argument over. -/
def takesOver : Conv → Bool
  | .owned | .deinit | .out => true
  | _ => false

/-- The name of a value that no variable holds. -/
def temporaryName : Name := "(expression temporary)"

/-- Whether an argument among `args` that must be destroyed by a call is made
before a later one that may raise. -/
def heldAcrossRaise (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => false
  | a :: rest => (explicitValue prog env a && anyRaisesIn prog env rest) || heldAcrossRaise prog env rest

/-- Whether the argument `e` of a call of `f` is a `None` whose type nothing
says: `f` is generic, and no argument gives the type parameter. It holds no
value of a type that lacks `Deinitable`. -/
def untypedNone (prog : Program) (f : Name) (e : Expr) : Bool :=
  (prog.generics.lookup f).isSome && e matches .call _ [.list _ []]

/-- Whether `e` names a function that only borrows an argument that must be destroyed by a call. -/
def borrowsExplicit (prog : Program) : Expr → Bool
  | .funRef f => (callSig prog f).toOption.any fun sig =>
      sig.params.any fun prm => prm.conv == .read && lacksBound prog prm.ty "Deinitable"
  | _ => false

mutual
/-- The first value found that the expression `e` would destroy and that must
be destroyed by a call (`explicitPlace`, `explicitValue`). `taken` says
whether the value of `e` itself has a new owner. A `deinit_with` whose function only
borrows what it is given destroys it (`keepsExplicit`). -/
def abandonedIn (prog : Program) (env : TyEnv) (taken : Bool) (e : Expr) : Option Name :=
  if !taken && !(e matches .withDrops .. | .temp ..) && explicitValue prog env e then some temporaryName else
  match e with
  | .withDrops e .. => abandonedIn prog env taken e
  | .temp _ e => abandonedIn prog env true e
  | .place p | .transfer p | .copy p => abandonedAt prog env p
  | .call f args =>
    if heldAcrossRaise prog env args then some temporaryName else
    let convs := ((callSig prog f).toOption.map (·.params.map (takesOver ·.conv))).getD (args.map fun _ => f != "len")
    abandonedArgs prog env (convs.zipWith (· || untypedNone prog f ·) args) args
  | .method p m args =>
    let callee := refCallee prog env (.method p m args)
    if m.startsWith readEndMethod && callee.any (·.1.params.any (keepsExplicit prog ·.ty)) ||
        m == "deinit_with" && args.any (borrowsExplicit prog) ||
        (heldAcrossRaise prog env args) ||
        (p matches .transferred _ | .deref _ (.temp ..)) && (explicitPlace prog env p).isSome &&
          anyRaisesIn prog env args then
      some temporaryName else
    let convs := (callee.map (·.1.params.map (takesOver ·.conv))).getD []
    abandonedAt prog env p <|> abandonedArgs prog env convs args
  | .callValue t c args =>
    if heldAcrossRaise prog env args then some temporaryName else
    let convs := match t with
      | .fn ps _ _ => ps.toList.map (takesOver ·.2.1)
      | _ => []
    abandonedIn prog env false c <|> abandonedArgs prog env convs args
  | .unary op a =>
    let m := operatorSig prog env (unaryMethod op) a
    abandonedIn prog env (m.any (·.params.head?.any (takesOver ·.conv))) a
  | .binary op a b =>
    let ps := ((operatorSig prog env (binaryMethod op) a).map (·.params.map (takesOver ·.conv))).getD []
    abandonedIn prog env (ps.headD false) a <|> abandonedIn prog env ((ps.drop 1).headD false) b
  | .list _ es | .listInit _ es =>
    if heldAcrossRaise prog env es then some temporaryName else
    abandonedArgs prog env (es.map fun _ => true) es
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => none

/-- `abandonedIn` for the arguments `args`, each taken over as `convs` says; an
argument beyond them is. -/
def abandonedArgs (prog : Program) (env : TyEnv) (convs : List Bool) (args : List Expr) : Option Name :=
  match args with
  | [] => none
  | a :: rest => abandonedIn prog env (convs.headD true) a <|> abandonedArgs prog env convs.tail rest

/-- `abandonedIn` for the expressions that locate the place `p`. -/
def abandonedAt (prog : Program) (env : TyEnv) (p : Place) : Option Name :=
  match p with
  | .var _ => none
  | .deref _ e => abandonedIn prog env true e
  | .field p _ | .transferred p => abandonedAt prog env p
  | .index p i => abandonedAt prog env p <|> abandonedIn prog env false i
end

mutual
/-- Whether control never gets past the statement `s`, as far as its text
says. -/
def leavesStmt (s : Stmt) : Bool :=
  match s with
  | .ret _ | .loopExit _ | .expr (.call "$raise" _) | .expr (.withDrops (.call "$raise" _) ..) => true
  | .ifElse c a b =>
    if c == .call "$finally" [] then leavesBlock a || leavesBlock b
    else (!canTake c true || leavesBlock a) && (!canTake c false || leavesBlock b)
  | .whileLoop c b => !canTake c false && !blockOwnExits b
  | _ => false

/-- `leavesStmt` for some statement of the block `b`. -/
def leavesBlock (b : List Stmt) : Bool :=
  match b with
  | [] => false
  | s :: rest => leavesStmt s || leavesBlock rest
end

/-- The variable that dies as the function returns its part `p`, when it must
be destroyed by a call: one that is not among those of `borrowed`, which only
name a value or end part by part. -/
def abandonedRest (prog : Program) (env : TyEnv) (borrowed : List Name) (p : Place) : Option Name :=
  let x := (splitPlace p).1
  if p matches .field .. | .index .. then if borrowed.contains x then none else explicitPlace prog env (.var x)
  else none

mutual
/-- The first value that the statement `s` would destroy with no variable
holding it, or by returning a part of the variable that does
(`abandonedRest`), and that must be destroyed by a call. -/
def abandonedStmt (prog : Program) (env : TyEnv) (borrowed : List Name) (s : Stmt) : Option Name :=
  match s with
  | .ret (some (.place p)) => abandonedAt prog env p <|> abandonedRest prog env borrowed p
  | .decl x _ (some e) => abandonedIn prog env (x != "_") e
  | .refDecl _ e | .ret (some e) => abandonedIn prog env true e
  | .assign p e => abandonedAt prog env p <|> abandonedIn prog env true e
  | .expr e | .discard e => abandonedIn prog env false e
  | .print es => abandonedArgs prog env (es.map fun _ => false) es
  | .ifElse c a b =>
    abandonedIn prog env false c <|>
      (if canTake c true then abandonedBlock prog env borrowed a else none) <|>
      (if canTake c false then abandonedBlock prog env borrowed b else none)
  | .whileLoop c b =>
    abandonedIn prog env false c <|> if canTake c true then abandonedBlock prog env borrowed b else none
  | .pass | .decl _ _ none | .ret none | .loopExit _ | .drop _ | .dropIfPresent _ => none

/-- `abandonedStmt` for the block `b`, each statement in the scope of the
variables before it, up to one that control never gets past. -/
def abandonedBlock (prog : Program) (env : TyEnv) (borrowed : List Name) (b : List Stmt) : Option Name :=
  match b with
  | [] => none
  | s :: rest =>
    abandonedStmt prog env borrowed s <|>
      if leavesStmt s then none else
        let borrowed := if let .refDecl x _ := s then x :: borrowed else borrowed
        abandonedBlock prog (edgeEnv prog env s) borrowed rest
end

/-- Whether `e` is a call of a method that takes the variable `x` as its
receiver. -/
def receivesWhole (x : Name) : Expr → Bool
  | .withDrops e .. => receivesWhole x e
  | .method p _ _ => p == .transferred (.var x)
  | _ => false

mutual
/-- Whether the statement `s` moves the value of the variable `x` whole to a
new owner, on some path. -/
def givesAway (x : Name) (s : Stmt) : Bool :=
  match s with
  | .ifElse _ a b => anyGivesAway x a || anyGivesAway x b
  | .whileLoop _ b => anyGivesAway x b
  | .expr e | .discard e | .assign _ e | .decl _ _ (some e) | .ret (some e) =>
    receivesWhole x e || (moves { slotsOf [] [] [] with kept := [] } e).contains (.var x)
  | _ => false

/-- `givesAway` for some statement of the block `b`. -/
def anyGivesAway (x : Name) (b : List Stmt) : Bool :=
  match b with
  | [] => false
  | s :: rest => givesAway x s || anyGivesAway x rest
end

mutual
/-- Whether one branch of an `if` in the statement `s` moves the variable `x`
whole and the other does not, where both go on to what follows. -/
def splitsWhole (x : Name) (s : Stmt) : Bool :=
  match s with
  | .ifElse _ a b =>
    (!leavesBlock a && !leavesBlock b && anyGivesAway x a != anyGivesAway x b) ||
      anySplitsWhole x a || anySplitsWhole x b
  | .whileLoop _ b => anySplitsWhole x b
  | _ => false

/-- `splitsWhole` for some statement of the block `b`. -/
def anySplitsWhole (x : Name) (b : List Stmt) : Bool :=
  match b with
  | [] => false
  | s :: rest => splitsWhole x s || anySplitsWhole x rest
end

/-- The first value found that the body of `fd` in the explicit program
`edged` (`edgedProgram`) would destroy and that must be destroyed by a call.
The source of the body has passed the checks of its uses, and one that is not
read (`MojoGrimoire.Comptime.stubBody`) destroys nothing. A `deinit`
parameter that only one of two branches moves whole dies whole at the end of
the other. `resolved` holds what the callees of `edged` resolve to
(`resolvedInOrder`). -/
def abandonedValue (edged : Program) (resolved : Resolutions) (fd : FunDecl) : Option Name :=
  if fd.body.filter (dropOf · |>.isNone) matches [.whileLoop (.bool true) []] then none else
  let env := paramEnv fd.params ++ [(resultName, fd.result)]
  let split := fd.params.find? fun p =>
    p.conv == .deinit && lacksBound edged p.ty "Deinitable" && anySplitsWhole p.name fd.body
  if let some p := split then some p.name else
  let dying := fd.resultOut.toList.map fun p => Stmt.dropIfPresent (.var p.name)
  match checkBody edged false .flow .deaths { fd with body := openBlock edged env dying .pass fd.body } none resolved with
  | .error (.missingExplicitDestruction x) => some x
  | _ => abandonedBlock edged env ((fd.params.filter (·.conv != .owned)).map (·.name)) fd.body

/-- The bodies of the program `prog` whose ends are checked elsewhere or
nowhere: the defaults that a struct takes from its traits (#1333), which the
order of the declarations leaves out and which are checked where the trait
stands, and the requirements of a trait and what stands for the signature of an imported function
(`importedCheck`), which have no body in which their parameters could die. -/
def takenBodies (prog : Program) : List Name :=
  ((prog.order.flatMap fun
    | .func _ => []
    | .struct i ms => match prog.structs[i]? with
      | some sd => (sd.methods.zipIdx.filter fun (_, j) => !ms.contains (.method j)).map (sd.name ++ "." ++ ·.1.name)
      | none => []) ++ prog.structs.flatMap fun sd => sd.required.map (methodCallee sd.name ·)) ++
    (prog.funs.map (·.name)).filter (isImportedCheck prog.mark)

/-- Whether what dies in the body named `w` needs no check. The library's own
functions and methods end each value that must be destroyed by a call, or a
call of them is an error, but for `deinit_with` with a function that only
borrows the elements. So do the bodies `taken` of the program (`takenBodies`). -/
def uncheckedEnds (taken : List Name) (w : Name) : Bool :=
  w.startsWith "$" && !w.startsWith "$listEachRead" &&
    !w.startsWith "$listEachClosure" && !w.startsWith "$ownerEachClosure" && !w.startsWith "$arrayEachRead" ||
    isAppliedName ((dotParts w).headD "") || taken.contains w

/-- What the check of the values that die in the bodies of a program needs of
the program, found once for all its bodies: the explicit bodies `edged`
(`edgedProgram`), each under its name, those that need no check, and the
structs that the declarations resolve. -/
structure BodyEnds where
  edged : Thunk Program
  bodies : Thunk (List (Name × FunDecl))
  taken : Thunk (List Name)
  resolved : Thunk Resolutions

/-- The `BodyEnds` of the program `terms` with the explicit bodies `edged`. It
has no bodies when no value has to be destroyed by a call. -/
def bodyEnds (terms : Program) (edged : Thunk Program) : BodyEnds where
  edged := edged
  bodies := Thunk.mk fun _ => if anyExplicit terms then sourceBodies edged.get else []
  taken := Thunk.mk fun _ => takenBodies terms
  resolved := Thunk.mk fun _ => resolvedInOrder edged.get

/-- The value that the body at `w` would wrongly destroy (`abandonedValue`), if
there is one (#2051). -/
def BodyEnds.abandonedAt (ends : BodyEnds) (w : Name) : Option Name :=
  (ends.bodies.get.lookup w).bind fun fd =>
    if uncheckedEnds ends.taken.get w then none else abandonedValue ends.edged.get ends.resolved.get fd

end MojoGrimoire.Check
