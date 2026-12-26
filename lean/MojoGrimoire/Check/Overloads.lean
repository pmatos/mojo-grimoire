import MojoGrimoire.Core.AnyTrait
import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Check.ViewConversions
import MojoGrimoire.Core.TextView
import MojoGrimoire.Check.Registers
import MojoGrimoire.Check.Traits

/-!
Which declaration of an overloaded name a call runs.

The compiler picks the candidate that needs the fewest implicit
conversions, then the one whose arguments mismatch its conventions least,
and then the one with the fewest bound parameters; a tie is an ambiguous
call (#417). Each declaration of the overloaded name is a candidate.

What a call knows of an argument is its type, whether it is a place that
may change, whether it is a constant, and, when it is a list literal with
no type of its own, the types it fits, as the forms of its elements give them.
The conversion of a literal, of a number, a text or a list, counts once, and
that of any other value twice (#1820). `None` becomes any optional value for
free. A list literal
passes to a borrowed parameter with one convention mismatch, and to an
owned one with none, or one when its type is register-passable. A
function value fits any type its name could convert to. Adding `raises`
costs one implicit conversion. Renaming parameters and widening their
conventions cost none (#1414). The selected call then checks whether
the argument itself converts (#418).

A register-passable value, such as an `Int`, passed in memory mismatches
its convention by one; a value passed to an owned parameter that is not a
temporary is an implicit copy, which mismatches by two; and a temporary
passed to a borrowed parameter mismatches by one, but a register-passable
constant, made of literals and operators but `and` and `or`, as `3 + 4`
is and `a + 1` is not. Each `ref` parameter
binds an origin of its own, which counts as a parameter for the tie of
bound parameters, so that `mut` is a better fit than `ref` on a place,
and `read` a better one than both.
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
it is a literal of a number, whether it has a trait such as `Writer` (`openTrait?`), whether it is a constant that a `var` parameter
copies, as `Int(3)` is and `2 + 2` is not (`copiedConstant`), which
types of optional values or of views it becomes one of, which types have
an `@implicit` initializer that takes it, whether the parameter that it
fills has the type of a parameter in brackets that may be any type
(`Markers.generic`), or the type of a literal (`Markers.literals`), whether it may change
what it shows, when it is a view, and whether it is what a call gives in memory (`given`). -/
structure ResArg where
  ty : Option Ty
  form : ArgForm
  litFit : Option (Ty → Bool) := none
  constant : Bool := false
  number : Bool := false
  hasTrait : Name → Bool := fun _ => false
  copied : Bool := false
  wraps : Ty → Bool := fun _ => false
  initializes : Ty → Bool := fun _ => false
  inMemory : Bool := false
  changes : Option Bool := none
  asLiteral : Bool := false
  given : Bool := false

/-- A declaration a call may run, and the name the call names it by, which
is the internal name of an overloaded declaration (`overloadName`),
whether it is a static method, and whether it is an initializer declared
`@implicit`. -/
structure Candidate where
  name : Name
  fd : FunDecl
  static : Bool := false
  implicit : Bool := false

/-- How well a candidate fits a call: the halves of the implicit conversions
it needs, among which count its parameters `*xs` and `**k` when none of them takes
an argument, one half each; how many literals stay what they are, for a parameter of
the type of a literal; whether one of them does (`Given.rank`); the convention
mismatches of its arguments; whether it has a `*xs`; its number of bound
parameters; and whether it is a static method that a value calls. Such a method
binds the value too, though it does not use it, and loses to a method that fits
equally well (#1819), as an initializer declared `@implicit` loses to one that is
not (#1917). `fails` says that the candidate competes but cannot be called
(`rejectsLiteral`). -/
structure Score where
  conversions : Nat
  literals : Nat := 0
  pack : Nat := 0
  mismatches : Nat
  star : Nat := 0
  bindings : Nat
  static : Bool := false
  fails : Bool := false
  implicit : Bool := false
  deriving DecidableEq, Repr

/-- What picking among the candidates of a call gives: the one it runs, no
candidate that fits, or more than one that fits equally well. -/
inductive Pick where
  | one (c : Candidate)
  | noneFit
  | ambiguous

/-- What the conversion of a value counts that is no literal: twice as much as
that of a literal (#1820). -/
def valueConversion : Nat := 2

/-- What the conversion of a text of the type `t` into one of the type `u`
counts (#1820): a literal is a `String` for free and a `StaticString` or a
view at one, a `String` is a view as any value converts, and a `StaticString`,
which is a view of a literal, is one for free and a `String` as any value
converts. A view becomes no other. -/
def textConversions? (t u : Ty) : Option Nat :=
  match t with
  | .str _ => if u == .string then some 0 else if u == staticText || isTextSpan u then some 1 else none
  | .string => if isTextSpan u then some valueConversion else none
  | t =>
    if t == staticText then (if isTextSpan u then some 0 else if u == .string then some valueConversion else none)
    else if isTextSpan t && isTextSpan u then some 0 else none

/-- What the conversion of the argument `a` counts: once for a literal of a number
or of a text, and as `valueConversion` says for any other value. -/
def ResArg.conversion (a : ResArg) : Nat :=
  if a.number || a.ty matches some (.str _) then 1 else valueConversion

/-- Whether the argument `a` fits the parameter `p` by type, and what its
implicit conversions count; none when it does not fit. A list literal with
no type of its own converts to a type it fits, with one, or to a view of a list
that it fits, with two; any other
argument fits its own type for free, and `None` any optional value. A function also fits a target
of `nameConverts`, at a cost of one only when the target adds `raises`.
A text fits another as `textConversions?` says, a view as `viewConversions?` says, a literal of a number fits any
number type but `Int`, a `Bool` the boolean
scalar (#1331), and a value an optional value (`ResArg.wraps`), each at the
cost of a conversion (`ResArg.conversion`).
An argument whose type the caller could not find fits any known type. A
pointer fits as `pointerCost` says. -/
def argConversions (a : ResArg) (p : Param) : Option Nat :=
  match a.litFit, a.ty with
  | some fits, _ => match p.ty with
    | .listIter t (.view _) => if fits (.list t) then some valueConversion else none
    | t => if fits t then some 1 else none
  | none, some t =>
    if let some n := viewConversions? valueConversion a.changes t p.ty then n
    else if t == p.ty || (openTrait? p.ty).any a.hasTrait then some 0
    else if let some n := textConversions? t p.ty then if p.conv matches .mutable | .out then none else some n
    else if isPointer t && isPointer p.ty then pointerCost t p.ty
    else if sameElements t p.ty then some 0
    else if nameConverts t p.ty then
      if (t, p.ty) matches (.fn _ _ .plain, .fn _ _ .mayRaise) then some 1 else some 0
    else if a.wraps p.ty || a.initializes p.ty then
      if p.conv matches .mutable | .out then none else some (if t == .noneType then 0 else a.conversion)
    else if converts t p.ty || a.number && p.ty.isNum || t == .bool && p.ty == .num .bool then
      some a.conversion
    else none
  | none, none => if p.ty == .unknown then none else some 0

/-- Whether the argument `a` is a literal that the parameter `p` takes as it is, since
its type is that of a literal (#1946). An `Int` made of `3` counts less than any
conversion, and a `FloatLiteral` made of it as much as a `Float64`. -/
def ResArg.keepsLiteral (a : ResArg) (p : Param) : Bool := a.asLiteral && argConversions a p == some 0

/-- Whether the argument `a` is a list literal with no type of its own. -/
def ResArg.untypedLiteral (a : ResArg) : Bool := a.litFit.isSome

/-- The convention mismatches of the argument `a` that a `read` parameter takes in
memory whatever its type is: one for `*xs`, or one of the type of a parameter in
brackets that may be any type. -/
def memoryMismatches (reg : Bool) (a : ResArg) : Nat :=
  match a.form with
  | .place _ => if reg then 1 else 0
  | _ => if reg && !a.constant then 2 else 1

/-- The convention mismatches of the argument `a` passed to the parameter
`p`, which are more for one taken in memory (`memoryMismatches`) and none when it cannot be passed to it: a `mut` parameter takes only
a place that may change, and no `out` parameter is a caller's. Some constants that are
no literals, as `True` is, are copied for a `var` parameter, as a variable
is. A list literal is no value of a view, so a `ref` view takes it at the cost of one more. -/
def argMismatches (prog : Program) (a : ResArg) (p : Param) : Option Nat :=
  let reg := inRegister prog p.ty
  let lvalue := a.form matches .place _
  let value := a.form matches .value | .transfer
  let literal := a.untypedLiteral
  match p.conv with
  | .read => some (if literal then 1 else if a.inMemory || standsForPack p.name then memoryMismatches reg a else if value && !(reg && a.constant) then 1 else 0)
  | .owned | .deinit => some ((if reg then 1 else 0) + (if lvalue || a.copied then 2 else 0))
  | .ref => some (if literal then (if p.ty matches .listIter _ (.view _) then 2 else 1)
    else (if reg then 1 else 0) + (if value && !(reg && a.constant) then 1 else 0))
  | .mutable => match a.form with
    | .place m => if m then some (if reg then 1 else 0) else none
    | _ => none
  | .out => none

/-- Whether the argument `a` fits the parameter `p` only as a text
converted to a `String` (#238, #1820), or by an `@implicit` initializer (#1753): a
temporary of its own. -/
def ResArg.madeTemporary (a : ResArg) (p : Param) : Bool :=
  a.litFit.isNone && ((a.ty matches some (.str _) || a.ty == some staticText) && p.ty == .string ||
    a.ty != some p.ty && a.initializes p.ty)

/-- Whether the argument `a` is a value outside memory, which a `ref` parameter
takes converted: a literal, or a value used by value that is no place (#1819). -/
def ResArg.outsideMemory (prog : Program) (a : ResArg) : Bool :=
  !a.given && !a.form matches .place _ && a.ty.any fun t => byValueIn prog t || t matches .str _ | .noneType

/-- Whether the argument `a` fits the parameter `p` only as an optional value that
holds it. -/
def ResArg.wrapped (a : ResArg) (p : Param) : Bool :=
  a.litFit.isNone && isOptionalTy p.ty && a.ty != some p.ty && a.wraps p.ty

/-- Whether the optional values of the type `t` hold values passed by
register. -/
def holdsRegister (prog : Program) : Ty → Bool
  | .struct s => (findStruct prog s).any fun d => match d.fields with
    | [(_, .list u)] => inRegister prog u
    | _ => false
  | _ => false

/-- The convention mismatches of the argument `a` passed to the parameter
`p` (`argMismatches`). A temporary that a conversion makes costs none,
whatever the convention, but binds no `mut` parameter, and a `ref` one only if it is
made of a value outside memory; an optional value that
one makes costs one when it holds a value passed by register. What the conversion
of any value but a function makes that is passed by register itself counts as a
literal. -/
def convertedMismatches (prog : Program) (a : ResArg) (p : Param) : Option Nat :=
  let binds := match p.conv with
    | .mutable | .out => false
    | .ref => a.outsideMemory prog
    | _ => true
  if a.wrapped p then
    if binds then some (if holdsRegister prog p.ty then 1 else 0) else none
  else if a.madeTemporary p && !inRegister prog p.ty then if binds then some 0 else none
  else if a.litFit.isNone && !(p.ty matches .fn ..) && inRegister prog p.ty && ((argConversions a p).getD 0) > 0 then
    if binds then argMismatches prog { a with form := .value, constant := true, copied := false } p else none
  else argMismatches prog a p

/-- What a call binds for the view of the type `t`: its origin and, if the type
leaves it open, whether the view may change what it shows. A `StringSpan` leaves
that open too. -/
def viewBindings (t : Ty) : Nat :=
  if isTextSpan t then 2 else match t with
  | .listIter _ (.view .inferred) => 2
  | .listIter _ (.view _) => 1
  | _ => 0

/-- What a call binds for the parameters `ps` beside their arguments: what gives the origin of
each `ref` parameter, of each view and of the pointers (`pointerBindings`), and the type of each
that takes any writer or any hasher. -/
def originBindings (ps : List Param) : Nat :=
  2 * ps.countP (·.conv == .ref) + ps.countP (opensAny ·.ty) + (ps.map (viewBindings ·.ty)).sum +
    pointerBindings (ps.map (·.ty))

/-- The number of bound parameters among the parameters `ps`: those a caller
passes, and those that the compiler binds too (`originBindings`). -/
def boundParams (ps : List Param) : Nat :=
  ps.length + originBindings ps

/-- The halves of implicit conversions and the convention mismatches of the
arguments `args` passed to the parameters `ps`; none when one does not
fit. -/
def scoreArgs (prog : Program) : List Param → List ResArg → Option (Nat × Nat)
  | [], [] => some (0, 0)
  | p :: ps, a :: args =>
    match argConversions a p, convertedMismatches prog a p, scoreArgs prog ps args with
    | some c, some m, some (c', m') => some (c + c', m + m')
    | _, _, _ => none
  | _, _ => none

/-- Whether one of the parameters `ps` is a `ref` view that takes a list literal with
no type of its own of `args`: the declaration competes, but it cannot be called
(#1819). -/
def rejectsLiteral (ps : List Param) (args : List ResArg) : Bool :=
  (ps.zip args).any fun (p, a) => a.untypedLiteral && p.conv == .ref && p.ty matches .listIter _ (.view _)

/-- How well the candidate `c` fits the arguments `args`, or none when one
does not fit: the sums of each argument's implicit conversions and
convention mismatches, with that of `ownMismatch`, and the candidate's bound
parameters. A method's receiver is its first argument. A static method has no
parameter for it, so when `received` holds, which says that the first argument
is a receiver, the static method is given the others. -/
def candidateScore (prog : Program) (args : List ResArg) (received : Bool) (c : Candidate) : Option Score :=
  let static := received && c.static
  let ps := (funSig c.fd false).params
  let args := if static then args.tail else args
  (scoreArgs prog ps args).map fun (conv, mism) =>
    ⟨conv, 0, 0, mism + ownMismatch prog c.fd, 0, boundParams ps + (if static then 1 else 0), static, rejectsLiteral ps args, c.implicit⟩

/-- Whether the score `s` is strictly better than `t`: fewer implicit
conversions, then more literals that stay what they are, then no argument for `*xs` or `**k`, then fewer convention
mismatches, then no `*xs`, then fewer bound parameters, then a method rather than a
static one, and then an initializer without `@implicit` rather than one with it. -/
def Score.better (s t : Score) : Bool :=
  let ranks := fun (u v : Score) =>
    [u.conversions, v.literals, u.pack, u.mismatches, u.star, u.bindings, if u.static then 1 else 0,
     if u.implicit then 1 else 0]
  ranks s t < ranks t s

/-- The candidate a call runs among those that fit it, each with its score:
the one that fits best (`Score.better`), none when none fits or the best one
cannot be called, and none of them when the best fit is a tie. -/
def pickScored (scored : List (Candidate × Score)) : Pick :=
  match scored with
  | [] => .noneFit
  | first :: rest =>
    let best := rest.foldl (fun (bc, bs) (c, s) => if s.better bs then (c, s) else (bc, bs)) first
    if scored.countP (fun (_, s) => s == best.2) > 1 then .ambiguous
    else if best.2.fails then .noneFit else .one best.1

/-- The candidate a call of the arguments `args`, the first of which is the
receiver when `received` holds, runs among `cands`. -/
def pickOverload (prog : Program) (args : List ResArg) (cands : List Candidate) (received : Bool := false) : Pick :=
  pickScored (cands.filterMap fun c => (candidateScore prog args received c).map (c, ·))

/-- What a call gives a candidate's parameters that take any number of arguments: how many it gives
`*xs`, and how many `**k`; none for one that the candidate does not have (#1917). -/
structure Given where
  xs : Option Nat := none
  keywords : Option Nat := none

/-- Whether such a parameter takes an argument, as 0 or 1. -/
def Given.rank (g : Given) : Nat := min 1 (g.xs.getD 0 + g.keywords.getD 0)

/-- The number of such parameters when none takes an argument. Each counts as the
conversion of a literal. -/
def Given.empty (g : Given) : Nat :=
  if g.rank == 1 then 0 else [g.xs, g.keywords].countP (·.isSome)

/-- What a call knows of the default value that the parameter `p` takes when no
argument fills it: it costs what a variable that may not change would. -/
def defaultArg (p : Param) : ResArg := { ty := some p.ty, form := .place false }

/-- The candidate a call runs among `cands`, each with what the call gives its `*xs` and `**k`, the
number of its parameters in brackets (`Markers.brackets`), its other
parameters, and the argument that fills each, or its default value
(`defaultArg`, #1740). The number of these does not count. A value makes the call
when `received` holds. -/
def pickBound (prog : Program) (cands : List (Candidate × Given × Nat × List (Param × ResArg)))
    (received : Bool := false) : Pick :=
  pickScored (cands.filterMap fun (c, any, brackets, given) =>
    let (ps, args) := given.unzip
    (scoreArgs prog ps args).map fun (conv, mism) =>
      let static := received && c.static
      (c, ⟨conv + any.empty, given.countP (fun (p, a) => a.keepsLiteral p), any.rank, mism + ownMismatch prog c.fd, if any.xs.isSome then 1 else 0,
        brackets + originBindings ps + (if static then 1 else 0), static, rejectsLiteral ps args, c.implicit⟩))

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
    let cs := cs.filter fun c => !cs.any (displaces ·.fd c.fd)
    -- A raising method with the same inputs and result as the supplied
    -- comparison does not displace it, even in a raising caller.
    if cs.any (·.fd.raises) && cs.any (suppliedComparison ·.fd) then
      cs.filter fun c => !(c.fd.raises && comparisonShape s c.fd)
    else cs
  | _ => []

end MojoGrimoire.Check
