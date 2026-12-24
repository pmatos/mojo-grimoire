import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.Traits

/-!
Which declaration of an overloaded name a call runs.

The compiler picks the candidate that needs the fewest implicit
conversions, where the conversion of a variable or of a value counts as much as
those of two literals, then the one with fewer steps that are less than one
(#1819), then the one whose arguments mismatch its conventions least,
and then the one with the fewest bound parameters; a tie is an ambiguous
call (#417). Each declaration of the overloaded name is a candidate.

What a call knows of an argument is its type, whether it is a place that
may change, whether it is a constant, and, when it is a list literal with
no type of its own, the types it fits, as the forms of its elements give them: it converts to
any list or array type it fits, or to an `Int`, at one implicit
conversion, and it
passes to a borrowed parameter with one convention mismatch, and to an
owned one with none, or one when its type is register-passable. A
function value fits any type its name could convert to. Adding `raises`
costs one implicit conversion. Renaming parameters and widening their
conventions cost none (#1414). The selected call then checks whether
the argument itself converts (#418).

A register-passable value, such as an `Int` or a view, passed in memory mismatches
its convention by one; a value passed to an owned parameter that is not a
temporary is an implicit copy, which mismatches by two; and a temporary
passed to a `read` or `ref` parameter mismatches by one, but a register-passable
constant, made of literals and operators but `and` and `or`, as `3 + 4`
is and `a + 1` is not. Such a constant that is not a literal of a number, as `True` and
`Int(3)`, is copied into an owned parameter like a place (#1819). Each `ref` parameter
binds an origin of its own, which counts as a parameter for the tie of
bound parameters, so that `mut` is a better fit than `ref` on a place,
and `read` a better one than both. A declaration that may raise mismatches
by one more, wherever the call stands, and a static method called through a
value binds that value as if it had a parameter for it (#1819).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- How a call's argument is passed: a place, which may be a place that
may change, a value, or a transfer `p^`, which passes as a value. -/
inductive ArgForm where
  | place (mutable : Bool)
  | value
  | transfer
  deriving DecidableEq, Repr

/-- What a call knows of an argument before it checks it: its type, how it
is passed, when it is a list literal with no type of its own, which
types it fits, as the forms of its elements give them, whether it is
a constant, made of literals and operators but `and` and `or`, whether
it is an integer literal, whose type is `Int` unless it converts, whether it is made
of literals of numbers alone, as `2 + 2` is and `Int(3)` is not, and which
types of optional values or of views it becomes one of, and which types have
an `@implicit` initializer that takes it. -/
structure ResArg where
  ty : Option Ty
  form : ArgForm
  litFit : Option (Ty → Bool) := none
  constant : Bool := false
  integer : Bool := false
  literal : Bool := false
  wraps : Ty → Bool := fun _ => false
  initializes : Ty → Bool := fun _ => false

/-- A declaration a call may run, and the name the call names it by, which
is the internal name of an overloaded declaration (`overloadName`), and
whether it is a static method. -/
structure Candidate where
  name : Name
  fd : FunDecl
  static : Bool := false

/-- How well a candidate fits a call: what the implicit conversions it needs count,
the steps that are less than one (`ResArg.settles`), the convention mismatches of
its arguments, its number of bound parameters, and whether it is a static method that a value calls. Such a method
binds the value too, though it does not use it, and loses to a method that fits
equally well (#1819). -/
structure Score where
  conversions : Nat
  settled : Nat
  mismatches : Nat
  bindings : Nat
  static : Bool := false
  deriving DecidableEq, Repr

/-- What picking among the candidates of a call gives: the one it runs, no
candidate that fits, or more than one that fits equally well. -/
inductive Pick where
  | one (c : Candidate)
  | noneFit
  | ambiguous

/-- Whether the argument `a` fits the parameter `p` by type, and with how
many implicit conversions; none when it does not fit. A list literal with
no type of its own converts to a type it fits, with one; any other
argument fits its own type for free. A function also fits a target
of `nameConverts`, at a cost of one only when the target adds `raises`.
A text literal fits a `String`, and `None` an optional value, for free too
(#1819), and an integer literal fits at a cost any number type but `Int`, and a
`Bool` the boolean scalar (#1331), and a value an optional value
(`ResArg.wraps`). The conversion of a literal of a number or a text counts one, and
that of any other argument two (#1819).
An argument whose type the caller could not find fits any known type. A
pointer fits as `pointerCost` says. -/
def argConversions (a : ResArg) (p : Param) : Option Nat :=
  let weight := if a.literal || a.ty matches some (.str _) then 1 else 2
  match a.litFit, a.ty with
  | some fits, _ => if fits p.ty then some 1 else none
  | none, some t =>
    if t == p.ty || (t matches .str _) && p.ty == .string then some 0
    else if isPointer t && isPointer p.ty then (pointerCost t p.ty).map (weight * ·)
    else if nameConverts t p.ty then
      if (t, p.ty) matches (.fn _ _ .plain, .fn _ _ .mayRaise) then some weight else some 0
    else if a.wraps p.ty || a.initializes p.ty then
      if p.conv matches .mutable | .out then none else some (if t == .noneType then 0 else weight)
    else if converts t p.ty || a.integer && p.ty.isNum || t == .bool && p.ty == .num .bool then some weight
    else none
  | none, none => if p.ty == .unknown then none else some 0

/-- Whether the argument `a` is a list literal with no type of its own. -/
def ResArg.untypedLiteral (a : ResArg) : Bool := a.litFit.isSome

/-- The convention mismatches of the argument `a` passed to the parameter
`p`, and none when it cannot be passed to it: a `mut` parameter takes only
a place that may change, and no `out` parameter is a caller's. -/
def argMismatches (prog : Program) (a : ResArg) (p : Param) : Option Nat :=
  let reg := keptByTransfer prog p.ty
  let lvalue := a.form matches .place _
  let temporary := a.form matches .value | .transfer && !(reg && a.constant)
  let literal := a.untypedLiteral
  -- A constant that is no literal is kept in a place of its own (#1819).
  let kept := lvalue || reg && a.constant && !a.literal
  match p.conv with
  | .read => some (if literal then 1 else if temporary then 1 else 0)
  | .owned | .deinit => some ((if reg then 1 else 0) + (if kept then 2 else 0))
  | .ref => some (if literal then 1
    else (if reg then 1 else 0) + (if temporary then 1 else 0))
  | .mutable => match a.form with
    | .place m => if m then some (if reg then 1 else 0) else none
    | _ => none
  | .out => none

/-- Whether the argument `a`, which fits the parameter `p`, is passed to it as the
temporary that a conversion makes (#1819). A function value, a view or a pointer that fits
another type of its kind makes none, nor does a list literal, whose type
`litFit` finds. -/
def ResArg.madeTemporary (a : ResArg) (p : Param) : Bool :=
  a.litFit.isNone && a.ty.any fun t => t != p.ty && !(t matches .fn ..) && !isView t && !isPointer t

/-- Whether the argument `a` is a value outside memory, which a `ref` parameter
takes converted: a literal, or a value used by value that is no place. -/
def ResArg.outsideMemory (prog : Program) (a : ResArg) : Bool :=
  !a.form matches .place _ && a.ty.any fun t => byValueIn prog t || t matches .str _ | .noneType

/-- Whether the parameter `p` takes the argument `a` through a step that is less than
a conversion: a text literal as anything but a text literal, or `None` as an optional
value (#1819). -/
def ResArg.settles (a : ResArg) (p : Param) : Bool :=
  a.ty.any fun t => (t matches .str _ | .noneType) && t != p.ty

/-- The mismatch that the conversion to the type `t` has of its own: one for an
optional value that holds a value used by value. -/
def conversionMismatches (prog : Program) (t : Ty) : Nat :=
  if (heldTy? prog t).any (byValueIn prog) then 1 else 0

/-- The convention mismatches of the argument `a` passed to the parameter
`p` (`argMismatches`). A temporary that a conversion makes costs what the conversion
does, and one more when it is not borrowed and its type is register-passable. It
binds no `mut` parameter, and a `ref` one only if it is made of a value outside
memory. -/
def convertedMismatches (prog : Program) (a : ResArg) (p : Param) : Option Nat :=
  if a.madeTemporary p then
    let made := conversionMismatches prog p.ty
    let kept := made + if keptByTransfer prog p.ty then 1 else 0
    match p.conv with
    | .read => some made
    | .owned | .deinit => some kept
    | .ref => if a.outsideMemory prog then some kept else none
    | .mutable | .out => none
  else argMismatches prog a p

/-- The number of bound parameters among the parameters `ps`: those a caller
passes, an origin for each `ref` parameter, which the compiler binds
too, and what it gives for the pointers (`pointerBindings`). -/
def boundParams (ps : List Param) : Nat :=
  ps.length + ps.countP (·.conv == .ref) + pointerBindings (ps.map (·.ty))

/-- The number of bound parameters of the declaration `fd` (`boundParams`). -/
def boundCount (fd : FunDecl) : Nat := boundParams (funSig fd false).params

/-- What the implicit conversions of the arguments `args` passed to the parameters
`ps` count (`argConversions`), the steps that are less than one
(`ResArg.settles`) and the convention mismatches; none when one does not fit. -/
def scoreArgs (prog : Program) : List Param → List ResArg → Option (Nat × Nat × Nat)
  | [], [] => some (0, 0, 0)
  | p :: ps, a :: args =>
    match argConversions a p, convertedMismatches prog a p, scoreArgs prog ps args with
    | some c, some m, some (c', l, m') => some (c + c', l + (if a.settles p then 1 else 0), m + m')
    | _, _, _ => none
  | _, _ => none

/-- The convention mismatch that the declaration `fd` has of its own: one when it
may raise (#1819). -/
def ownMismatch (fd : FunDecl) : Nat := if fd.raises then 1 else 0

/-- How well the candidate `c` fits the arguments `args`, or none when one
does not fit: the sums of each argument's implicit conversions and
convention mismatches, with that of `ownMismatch`, and the candidate's bound
parameters. A method's receiver is its first argument. A static method has no
parameter for it, so when `received` holds, which says that the first argument
is a receiver, the static method is given the others. -/
def candidateScore (prog : Program) (args : List ResArg) (received : Bool) (c : Candidate) : Option Score :=
  let static := received && c.static
  (scoreArgs prog (funSig c.fd false).params (if static then args.tail else args)).map fun (conv, settled, mism) =>
    ⟨conv, settled, mism + ownMismatch c.fd, boundCount c.fd + (if static then 1 else 0), static⟩

/-- Whether the score `s` is strictly better than `t`: fewer implicit
conversions, then fewer steps that are less than one, then fewer convention
mismatches, then fewer bound parameters, and then a method rather than a static one. -/
def Score.better (s t : Score) : Bool :=
  let ranks := fun (u : Score) => [u.conversions, u.settled, u.mismatches, u.bindings, if u.static then 1 else 0]
  ranks s < ranks t

/-- The candidate a call runs among those that fit it, each with its score:
the one that fits best (`Score.better`), none when none fits, and none of
them when the best fit is a tie. -/
def pickScored (scored : List (Candidate × Score)) : Pick :=
  match scored with
  | [] => .noneFit
  | first :: rest =>
    let best := rest.foldl (fun (bc, bs) (c, s) => if s.better bs then (c, s) else (bc, bs)) first
    if scored.countP (fun (_, s) => s == best.2) == 1 then .one best.1 else .ambiguous

/-- The candidate a call of the arguments `args`, the first of which is the
receiver when `received` holds, runs among `cands`. -/
def pickOverload (prog : Program) (args : List ResArg) (cands : List Candidate) (received : Bool := false) : Pick :=
  pickScored (cands.filterMap fun c => (candidateScore prog args received c).map (c, ·))

/-- The candidate a call runs among `cands`, each with the parameters that
an argument fills, and that argument (#1740). A parameter that takes its
default value counts for nothing. A value makes the call when `received`
holds. -/
def pickBound (prog : Program) (cands : List (Candidate × List (Param × ResArg))) (received : Bool := false) : Pick :=
  pickScored (cands.filterMap fun (c, given) =>
    let (ps, args) := given.unzip
    (scoreArgs prog ps args).map fun (conv, settled, mism) =>
      let static := received && c.static
      (c, ⟨conv, settled, mism + ownMismatch c.fd, boundParams ps + (if static then 1 else 0), static⟩))

/-- The declarations among `ds` of the name `base`, each with its internal
name, when they are an overload set the model renamed: one of them is
`base$1`, and no two have one name. -/
def candidatesIn (ds : List FunDecl) (base : Name) : List Candidate :=
  if !ds.any (·.name == overloadName base 1) then [] else
    let ds := ds.filter fun fd => baseName fd.name == base
    if decide (ds.map (·.name)).Nodup then ds.map fun fd => { name := fd.name, fd } else []

/-- The declarations of the free function `base` that a call chooses
among (`candidatesIn`). -/
def funCandidates (prog : Program) (base : Name) : List Candidate :=
  candidatesIn prog.funs base

/-- The declarations of the method `base` of the type `t` that a call
chooses among (`candidatesIn`). -/
def methodCandidates (prog : Program) (t : Ty) (base : Name) : List Candidate :=
  match t with
  | .struct s =>
    let cs := (findStruct prog s).elim [] fun sd =>
      (candidatesIn sd.methods base).map fun c => { c with static := sd.statics.contains c.name }
    -- A raising method with the same inputs and result as the supplied
    -- comparison does not displace it, even in a raising caller.
    if cs.any (·.fd.raises) && cs.any (suppliedComparison ·.fd) then
      cs.filter fun c => !(c.fd.raises && comparisonShape s c.fd)
    else cs
  | _ => []

end MojoGrimoire.Check
