import MojoGrimoire.Check.Env

/-!
Which declaration of an overloaded name a call runs.

The compiler picks the candidate that needs the fewest implicit
conversions, then the one whose arguments mismatch its conventions least,
and then the one with the fewest bound parameters; a tie is an ambiguous
call (#417). Each declaration of the overloaded name is a candidate.

What a call knows of an argument is its type, whether it is a place that
may change, and, when it is a list literal, its length and element type:
a list literal with no type of its own converts to any list or array
type it fits, or to an `Int`, which costs one implicit conversion, and it
passes to an owned parameter without a convention mismatch and to a
borrowed one with one. Any other argument fits its own type alone.

A register-passable value, such as an `Int`, passed in memory mismatches
its convention by one; a value passed to an owned parameter that is not a
temporary is an implicit copy, which mismatches by two; and a temporary
passed to a borrowed parameter mismatches by one. Each `ref` parameter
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

/-- What a call knows of a list literal argument: the type of its
elements, if they have one, its length, and whether it is a literal with
no type of its own, which converts to any type it fits. -/
structure LitInfo where
  elem : Option Ty
  len : Nat
  untyped : Bool
  deriving DecidableEq, Repr

/-- What a call knows of an argument before it checks it: its type, how it
is passed, and, when it is a list literal, what the literal holds. -/
structure ResArg where
  ty : Option Ty
  form : ArgForm
  lit : Option LitInfo := none
  deriving DecidableEq, Repr

/-- A declaration a call may run, and the name the call names it by, which
is the internal name of an overloaded declaration (`overloadName`). -/
structure Candidate where
  name : Name
  fd : FunDecl

/-- How well a candidate fits a call: the implicit conversions it needs,
the convention mismatches of its arguments, and its number of bound
parameters. -/
structure Score where
  conversions : Nat
  mismatches : Nat
  bindings : Nat
  deriving DecidableEq, Repr

/-- What picking among the candidates of a call gives: the one it runs, no
candidate that fits, or more than one that fits equally well. -/
inductive Pick where
  | one (c : Candidate)
  | noneFit
  | ambiguous

/-- Whether the list literal with no type of its own that `li` describes
fits the type `t`: with one implicit conversion, to a list of its
elements' type or an array of its length. An `Int`, a vector of one
element, takes a literal of `Int`s of any length here, whose length its
initializer checks once it runs. -/
def litConversions (li : LitInfo) (t : Ty) : Option Nat :=
  match li.elem, t with
  | none, .array _ n => if n == li.len then some 1 else none
  | none, .list _ => some 1
  | none, .int => some 1
  | some e, .array u n => if n == li.len && e == u then some 1 else none
  | some e, .list u => if e == u then some 1 else none
  | some e, .int => if e == .int then some 1 else none
  | _, _ => none

/-- Whether the argument `a` fits the parameter `p` by type, and with how
many implicit conversions; none when it does not fit. A list literal with
no type of its own converts (`litConversions`); any other argument fits
its own type, and one whose type the caller could not find fits any. -/
def argConversions (a : ResArg) (p : Param) : Option Nat :=
  match a.lit.filter (·.untyped), a.ty with
  | some li, _ => litConversions li p.ty
  | none, some t => if t == p.ty then some 0 else none
  | none, none => if p.ty == .unknown then none else some 0

/-- Whether the argument `a` is a list literal with no type of its own. -/
def ResArg.untypedLiteral (a : ResArg) : Bool := a.lit.map (·.untyped) |>.getD false

/-- The convention mismatches of the argument `a` passed to the parameter
`p`, and none when it cannot be passed to it: a `mut` parameter takes only
a place that may change, and no `out` parameter is a caller's. -/
def argMismatches (prog : Program) (a : ResArg) (p : Param) : Option Nat :=
  let reg := byValueIn prog p.ty
  let lvalue := a.form matches .place _
  let value := a.form matches .value | .transfer
  let literal := a.untypedLiteral
  match p.conv with
  | .read => some (if literal then 1 else if value && !reg then 1 else 0)
  | .owned | .deinit => some (if literal then 0
    else (if reg then 1 else 0) + (if lvalue then 2 else 0))
  | .ref => some (if literal then 1
    else (if reg then 1 else 0) + (if value then 1 else 0))
  | .mutable => match a.form with
    | .place m => if m then some (if reg then 1 else 0) else none
    | _ => none
  | .out => none

/-- The parameters that a caller passes to the declaration `fd`: those of
its signature (`funSig`), its receiver's first for a method. -/
def passedParams (fd : FunDecl) (method : Bool) : List Param :=
  (funSig fd method).params

/-- The number of bound parameters of the declaration `fd`: those a caller
passes, and an origin for each `ref` parameter, which the compiler binds
too. -/
def boundCount (fd : FunDecl) (method : Bool) : Nat :=
  let ps := passedParams fd method
  ps.length + ps.countP (·.conv == .ref)

/-- The implicit conversions and the convention mismatches of the
arguments `args` passed to the parameters `ps`; none when one does not
fit. -/
def scoreArgs (prog : Program) : List Param → List ResArg → Option (Nat × Nat)
  | [], [] => some (0, 0)
  | p :: ps, a :: args =>
    match argConversions a p, argMismatches prog a p, scoreArgs prog ps args with
    | some c, some m, some (c', m') => some (c + c', m + m')
    | _, _, _ => none
  | _, _ => none

/-- How well the candidate `c` fits the arguments `args`, or none when one
does not fit: the sums of each argument's implicit conversions and
convention mismatches, and the candidate's bound parameters. -/
def candidateScore (prog : Program) (method : Bool) (args : List ResArg)
    (c : Candidate) : Option Score :=
  let ps := passedParams c.fd method
  (scoreArgs prog ps args).map fun (conv, mism) =>
    ⟨conv, mism, boundCount c.fd method⟩

/-- Whether the score `s` is strictly better than `t`: fewer implicit
conversions, then fewer convention mismatches, then fewer bound
parameters. -/
def Score.better (s t : Score) : Bool :=
  s.conversions < t.conversions ||
    (s.conversions == t.conversions &&
      (s.mismatches < t.mismatches ||
        (s.mismatches == t.mismatches && s.bindings < t.bindings)))

/-- The candidate a call of the arguments `args` runs among `cands`, whose
declarations are called as methods when `method` holds: the one that fits
best (`Score.better`), none when none fits, and none of them when the best
fit is a tie. -/
def pickOverload (prog : Program) (method : Bool) (args : List ResArg)
    (cands : List Candidate) : Pick :=
  let scored := cands.filterMap fun c => (candidateScore prog method args c).map (c, ·)
  match scored with
  | [] => .noneFit
  | first :: rest =>
    let best := rest.foldl (fun (bc, bs) (c, s) => if s.better bs then (c, s) else (bc, bs)) first
    if scored.countP (fun (_, s) => s == best.2) == 1 then .one best.1 else .ambiguous

/-- The kind of the convention `c` that tells overloads apart: the compiler
takes `imm` and `mut` as one, and `var` and `deinit` as one. -/
def overloadKind : Conv → Conv
  | .mutable => .read
  | .deinit => .owned
  | c => c

/-- The declarations of the free function `base`, each with its internal
name, when they are an overload set the model renamed: more than one, and
no two of one name. -/
def funCandidates (prog : Program) (base : Name) : List Candidate :=
  let ds := prog.funs.filter fun fd => baseName fd.name == base
  if ds.length > 1 && decide (ds.map (·.name)).Nodup then
    ds.map fun fd => ⟨fd.name, fd⟩
  else []

/-- The declarations of the method `base` of the type `t`, each with its
internal name, when they are an overload set the model renamed. -/
def methodCandidates (prog : Program) (t : Ty) (base : Name) : List Candidate :=
  match t with
  | .struct s => (findStruct prog s).elim [] fun sd =>
    let ds := sd.methods.filter fun fd => baseName fd.name == base
    if ds.length > 1 && decide (ds.map (·.name)).Nodup then
      ds.map fun fd => ⟨fd.name, fd⟩
    else []
  | _ => []

end MojoGrimoire.Check
