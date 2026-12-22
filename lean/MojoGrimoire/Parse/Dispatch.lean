import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.SelfType
import MojoGrimoire.Check.Methods

/-!
Which method of a struct an operator or a call calls, as inference decides it
(#191). An operator or a call on a struct value calls the method that the
struct declares itself, with the operand read by reference, as the pinned
nightly does. Inference makes it a call of the method as a function,
`S.m(r, …)` (`MojoGrimoire.Core.methodCallee`), which the checker, elaboration and the
interpreter treat as any other call.

A binary operator `a op b` calls the method of `a`'s struct that `op`
names, such as `__add__` or `__lt__`, when `b` fits its parameter.
Otherwise it calls the reflected method of `b`'s struct, such as
`__radd__` for `+`, or `__gt__` for `<`, when `a` fits its parameter, so
also when `a` is a built-in value or a struct that lacks the method, of any
type, its own too; `==` and `!=` reflect to themselves. When neither fits,
the method of `a`'s struct is called, and the checker reports its misfit.
A method that the compiler looks up and whose signature fails to resolve,
such as one that takes another number of operands than its operator, is
called as one that fits, so that its misfit is the error where the
compiler reports it (#231).
A method fits only when its receiver and its other operand can be passed
with their conventions: a `mut` parameter, `self` among them, takes only
what may change, a place or a returned reference (`TyEnv.mutableAt`);
with no such method, the operator stays as it is, and the checker
reports the method that `a`'s type lacks, or the misfit of its built-in
operator. `!=` never falls back to `__eq__`, nor `>` to `__lt__` of the
left operand. The methods that comparison traits supply are present
before lookup (`supplyComparisons`, #194).

`-a` calls `__neg__`, `+a` `__pos__`, and `not a` negates what `__bool__` gives, or
calls the `__invert__` of its result, whose type it gives (`invertTy`,
#420). `a and b`
and `a or b` convert each struct operand with `__bool__`, and each `Int`,
String or list operand with `truth` (#187). With two operands of the same
tested type, the operator instead gives the operand that decides.
`p += e` and the other
in-place operators call `__iadd__` and its like (`inPlaceMethod`) of `p`'s
struct, with no fallback to `__add__`. A subscript `p[i]` read as a value calls
`__getitem__`, and assigned calls `__setitem__` when the struct declares
both. A call `f(…)` of a variable `f` whose struct declares `__call__`
calls that method. The variable hides a function or struct of the
same name, a prelude name such as `len` included. So does a call `p.f(…)` of a field `f` whose struct
declares `__call__`, when the receiver's struct has no method `f` (#196).

A bare `p^` on an operand of a comparison that borrows it, a String's,
an array's, a list's or a struct's whose parameter is `read` or `ref`,
is the place `transferred p`: Mojo warns that the transfer has no effect,
and `p` stays usable (`borrowedOperand`, #84). One passed to a `var`
parameter stays a transfer, which moves the value. Built-in `String`, `print`
and `len` borrow a bare `p^` too. A mixed `and` or `or` borrows it on
the left even for a `var` or `deinit self`, which takes a copy. On the
right and under `not`, the call follows the convention of `self`.

Inference also gives `p^` its meaning when `p` is used by value
(`byValueIn`): a number, a `Bool`, `None` (#131) or a
`TrivialRegisterPassable` struct (#217). Mojo does not move such a value:
it uses the place `p`, which inference puts in its stead wherever `p` is, also an
element of a list or an array, or a field of one, which keeps its value,
and before a field or a method, which then take `p` itself: a `var self`
method copies it, and a `mut self` one changes it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The types of the variables in scope, innermost first, the variables
that may not change: loop counters, `read` and `ref` parameters, and `ref` bindings that
may not change what they point to, and the structs that the declarations
resolve in their order (`MojoGrimoire.Check.resolvedInOrder`), found once
for the program (#880). -/
structure TyEnv where
  vars : List (Name × Ty)
  fixed : List Name := []
  resolved : List Name
  localRefs : List Name := []
  counters : List Name := []
  /-- Only the walk for excluded constructs marks the result of a
  malformed range call. Ordinary inference gives the call no type. -/
  invalidRange : Option Ty := none

/-- The type of the variable `x`. -/
def TyEnv.lookup (env : TyEnv) (x : Name) : Option Ty := env.vars.lookup x

/-- The variables after `x` of type `t` is declared. -/
def TyEnv.push (env : TyEnv) (x : Name) (t : Ty) : TyEnv := { env with vars := (x, t) :: env.vars }

/-- Bind the counter of a `for` in its body. The name itself is fixed,
but a `ref` may change the slot (#1029). A discard binds nothing. -/
def TyEnv.counter (env : TyEnv) (x : Name) (element : Ty) : TyEnv :=
  if x == "_" then env else
    { env.push x element with fixed := x :: env.fixed, counters := x :: env.counters }

/-- A subscript gives an element of the receiver's type. During the
subset walk it also carries a malformed range call's missing result,
just as a call to the getter by name does (#239). -/
def TyEnv.indexInfo (env : TyEnv) (receiver : Option Ty) : Option Ty × Bool :=
  if receiver == env.invalidRange then (receiver, false) else
  match receiver.bind (fun t => (subscriptType t).toOption) with
  | some (t, range) => (some t, range)
  | none => (none, false)

/-- The element's type, irrespective of how its getter is called. -/
def TyEnv.indexResult (env : TyEnv) (receiver : Option Ty) : Option Ty :=
  (env.indexInfo receiver).1

/-- Whether a method's index is inferred independently of its
parameter, so even a singleton literal keeps its own type. -/
def genericIndexArg (t : Option Ty) (m : Name) : Bool :=
  m == arrayGetName || (m == "__getitem__" && (t.bind rangeType?).isSome)

/-- The type of the place `p`. -/
def TyEnv.placeTy (prog : Program) (env : TyEnv) : Place → Option Ty
  | .var x => env.lookup x
  | .field p f => (env.placeTy prog p).bind fun t => (fieldOf prog t f).toOption
  | .index p _ => env.indexResult (env.placeTy prog p)
  | .transferred p => env.placeTy prog p
  | .deref _ (.call f args) =>
    if builtinRange prog f && !rangeArity args.length then env.invalidRange
    else if f == "String" && (env.lookup f).isNone && builtinName prog f then some .string
    else (callSig prog f).toOption.map (·.result)
  | .deref _ (.method p m args) => do
    let t ← env.placeTy prog p
    if some t == env.invalidRange then return t
    return (← (methodSig prog t m args.length).toOption).result
  | .deref .. => none

/-- Whether the place is the element of a number, `k[i]`: its base is an
`Int` or another number, so it is a temporary the compiler passes, not a location (#222). -/
def TyEnv.intElemPlace (prog : Program) (env : TyEnv) : Place → Bool
  | .index q _ => (env.placeTy prog q).any (·.isNum)
  | _ => false

mutual
/-- Whether a place may change, following a returned reference to its origins. -/
def TyEnv.freePlace (env : TyEnv) (prog : Program) : Place → Bool
  | .var x => !env.fixed.contains x
  | .field p _ | .index p _ => env.freePlace prog p
  | .transferred _ => false
  | .deref _ e => env.mutableAt prog e

/-- Whether the operand `e` may change: a place into a variable that may,
which is no element of an `Int`, or a call that returns a reference whose
origins are all parameters it may change, `mut` ones, or `ref` ones passed
what may change. -/
def TyEnv.mutableAt (prog : Program) (env : TyEnv) : Expr → Bool
  | .place p => env.freePlace prog p && !env.intElemPlace prog p
  | .call f args => match callSig prog f with
    | .ok ⟨_, prms, _, some os@(_ :: _), _⟩ => env.mutableArgs prog os prms args
    | _ => false
  | .method p m args =>
    match (env.placeTy prog p).bind fun t => (methodSig prog t m args.length).toOption with
    | some ⟨self, prms, _, some os@(_ :: _), _⟩ =>
      (self.all fun s => !os.contains s.name || s.conv == .mutable ||
        (s.conv == .ref && env.freePlace prog p)) && env.mutableArgs prog os prms args
    | _ => false
  | _ => false

/-- Whether the arguments `as` passed to `prms` may change what a reference
into the parameters `os` points to. -/
def TyEnv.mutableArgs (prog : Program) (env : TyEnv) (os : List Name) :
    List Param → List Expr → Bool
  | prm :: prms, a :: as =>
    (!os.contains prm.name || prm.conv == .mutable || (prm.conv == .ref && env.mutableAt prog a))
      && env.mutableArgs prog os prms as
  | _, _ => true
end

/-- Whether the operand `e` may be passed to the parameter `prm` with its
convention: a `mut` parameter takes only what may change. A subscript of
a struct with a setter is let through, for the checker to reject: its
write-back is not yet modelled (#198). -/
def TyEnv.canPass (prog : Program) (env : TyEnv) (e : Expr) (prm : Param) : Bool :=
  prm.conv != .mutable || env.mutableAt prog e || match e with
    | .place p => env.intElemPlace prog p
    | .call g _ => lateGetter prog g
    | _ => false

/-- The struct named by the type `t`, and its method `m`, when `t` is a
struct that declares it. -/
def declaredMethod (prog : Program) (t : Option Ty) (m : Name) : Option (Name × FunDecl) :=
  match t with
  | some (.struct s) => ((findStruct prog s).bind (findMethod · m)).map (s, ·)
  | _ => none

/-- The call of the `__call__` method `fd` of the struct `s` on the place
`q`, with the other arguments `args`, and the method's result. -/
def callOfCallable (s : Name) (fd : FunDecl) (q : Place) (args : List Expr) : Expr × Option Ty :=
  (.call (methodCallee s "__call__") (.place q :: args), some fd.result)

/-- The parameter of the method `fd` that takes the other operand of a
binary operator, when `fd` takes exactly one after `self`. An operator's
`out` result is not an operand (#215), including when a source method
competes with a comparison default under an internal overload name.
A getter still takes its index from the declared parameter pair. -/
def otherParam (fd : FunDecl) : Option Param :=
  let ps := if inferredOperatorArity (baseName fd.name) == some 2 then
    fd.params.filter (·.conv != .out) else fd.params
  match ps with
  | [_, prm] => some prm
  | _ => none

/-- The method that the binary operator `op` calls on operands of types
`ta` and `tb`: its struct, the method, and whether it is reflected.
`fitsA prm` and `fitsB prm` say whether the type of the left and the right
operand fits the parameter `prm`, and `canA prm` and `canB prm` whether
the operand may be passed with its convention: a `mut` parameter, `self`
among them, takes only a place that may change. A method that its
receiver or its other operand cannot be passed to is not viable, as in
the compiler. A method that the compiler looks up, the forward one, and the
reflected one when the forward one is not viable, is called when its
resolution fails (`MojoGrimoire.Check.methodResolution`), as when it takes
another number of operands than its operator or a parameter of no type:
the compiler rejects that as it resolves the method's signature, before
it matches its parameters, and the call's misfit is that error (#231),
from the structs that the declarations resolve in their order
(`resolved`). `pick` selects between a trait default and a differently shaped
source method before testing each direction. A tie does not prevent
trying the reflected method. `none` leaves the operator
as it is. -/
def chooseBinary (prog : Program) (resolved : List Name) (op : BinOp) (ta tb : Option Ty)
    (fitsA fitsB canA canB : Param → Bool) (pick : Name → FunDecl → Bool → FunDecl) :
    Option (Name × FunDecl × Bool) :=
  let forward := (declaredMethod prog ta (binaryMethod op)).map fun (s, fd) => (s, pick s fd false)
  let reflected := (declaredMethod prog tb (reflectedMethod op)).map fun (s, fd) => (s, pick s fd true)
  let viable (self other : Param → Bool) (m : Option (Name × FunDecl)) :=
    m.any fun (s, fd) => (MojoGrimoire.Check.methodResolution prog resolved s fd matches .error _) ||
      !isAmbiguousName fd.name && (MojoGrimoire.Check.funSig fd true).self.all self &&
        (otherParam fd).any other
  if viable canA (fun p => fitsB p && canB p) forward then forward.map fun (s, fd) => (s, fd, false)
  else if viable canB (fun p => fitsA p && canA p) reflected then
    reflected.map fun (s, fd) => (s, fd, true)
  else if forward.isNone && reflected.any (fun (_, fd) =>
      isNoMatchName fd.name || isAmbiguousName fd.name) then
    reflected.map fun (s, fd) => (s, fd, true)
  else forward.map fun (s, fd) => (s, fd, false)

/-- The expression `e`, but the place `p^` for a transfer `p^`, which the
compiler checks as a transfer and borrows: the argument of `List[u](p^)`
(#103), the target of `ref r = p^` (#102), the value of `_ = p^` (#250),
an operand of a comparison
that borrows it (`borrowedOperand`), a built-in `String`, `print` or `len` argument,
the left operand of a mixed `and` or `or` (#84), and an `Int`, String or list that
`not`, a mixed `and` or `or`, or a condition tests (#187). -/
def borrowedTransfer : Expr → Expr
  | .transfer p => .place (.transferred p)
  | e => e

/-- The arguments `as` of a call, the one argument of `__init__` on a list
of the elements `init` borrowed, as that of `List[T](…)` is. -/
def borrowedSource (init : Option Ty) : List Expr → List Expr
  | [a] => if init.isSome then [borrowedTransfer a] else [a]
  | as => as

/-- The operand `e` of type `t` of a mixed `and` or `or`, or a condition,
converted with `__bool__` when a struct declares it. For an `Int`, a
String or a list the test borrows a transfer (`borrowedTransfer`, #187). A
number's literal is its truth value. A function has none (#418). -/
def toBool (prog : Program) (e : Expr) (t : Option Ty) : Expr :=
  match declaredMethod prog t "__bool__" with
  | some (s, _) => .call (methodCallee s "__bool__") [e]
  | none =>
    if let some b := literalTruth? e then .bool b
    else if t.any builtinTested || t.any (· matches .fn ..) then
      .unary .truth (borrowedTransfer e)
    else e

/-- A call without a signature may have the type of a declared
struct or the built-in result of `Error`, `String`, `len` or `print`.
Keep a declared type even when construction fails. -/
def unsignedResult (prog : Program) (f : Name) : Option Ty :=
  if (findStruct prog f).isSome then some (.struct f)
  else if f == "Error" || f == "$caught" then some (errorTy prog)
  else if f == "String" then some .string
  else if f == "len" then some .int
  else if f == "print" then some .noneType
  else none

/-- The operand `e` of the comparison `op`, which borrows it when `reads`
holds: a transfer `p^` there is the place `transferred p`, since Mojo
borrows it and warns that the transfer has no effect (#84). An array's or
a list's comparison takes its operands by `read`, and a struct's method
borrows an operand whose parameter is `read` or `ref`, but takes one
passed `var`. Any other operand is unchanged. -/
def borrowedOperand (op : BinOp) (reads : Bool) (e : Expr) : Expr :=
  if compares op && reads then borrowedTransfer e else e

/-- Whether the type `t` is an array's or a list's, whose comparisons take
their operands by `read`. -/
def seqTy (t : Option Ty) : Bool := t matches some (.array ..) | some (.list _)

/-- A borrowed iterator shares the list's origin. A consuming iterator
instead owns its remaining elements. -/
def borrowedIterator : Ty → Bool
  | .listIter _ k => k != .consuming
  | _ => false

/-- A borrowed iterator's copies and transfers keep the same origin.
A loop uses a fresh cursor even when its source is marked as a transfer.
An explicit transfer to a variable instead ends the old binding. -/
def iteratorOrigin (loop : Bool) : Expr → Expr
  | .copy p | .place p => .method p "__iter__" []
  | .transfer p => .method p (if loop then "__iter__" else "$moveIterator") []
  | e => e

/-- A traversal's private bindings and the part that runs for each
element. The source is evaluated once, outside the body scope. -/
structure ForLoop where
  setup : List Stmt
  more : Expr
  next : List Stmt
  inner : TyEnv
  outer : TyEnv

/-- A borrowed traversal shares the list with its origin. Snapshot the
length, then locate the element on every visit. An owned traversal
instead removes the first element, leaving the suffix for the next
iteration or for cleanup on an early exit. Both advance before the user
body, even when it immediately continues (#1214). The binding `b` says
what the name is (#1594): a plain one may not change; `for var` binds a
variable of its own, a copy of a borrowed element or the owned element
itself; `for ref` binds a reference to the element of the borrowed list
`list` at the cursor's position, which may change where the list may
(`free`). -/
def TyEnv.listLoop (env : TyEnv) (x : Name) (elem storage : Ty) (source : Expr)
    (b : LoopBinding := .plain) (list : Option Place := none) (free : Bool := true) :
    ForLoop :=
  let suffix := toString env.vars.length
  let name := "$items" ++ suffix
  let items := Place.var name
  let outer := env.push name storage
  let own := if b == .var then outer.push x elem else outer.counter x elem
  if !borrowedIterator storage then
    let more := if storage matches .listIter .. then "$remaining" else "__bool__"
    ⟨[.decl name storage (some source)], .method items more [],
      b.bind x elem (.method items "$takeFirst" []), own, outer⟩
  else
    let cursor := "$cursor" ++ suffix
    let start := Stmt.decl cursor (RangeType.mk .zero .int).ty
      (some (.method items "$positions" []))
    let index := Expr.call rangeNext [.place (.var cursor)]
    let read := Expr.method items "$element" [index]
    let next := if x == "_" then Stmt.discard read
      else if b == .var then .decl x elem (some read)
      else match b, list with
        | .ref, some q => .refDecl x (.place (.index q index))
        | _, _ => .refDecl x read
    let next := [next]
    let fixed := if b == .ref && free then outer.fixed else x :: outer.fixed
    let inner := if x == "_" then outer else if b == .var then own else
      { outer.push x elem with fixed, localRefs := x :: outer.localRefs }
    ⟨[.refDecl name source, start], .call rangeMore [.place (.var cursor)], next, inner, outer⟩

/-- A list place or a reference result borrows, while an owned result or
transfer gives up the list. Other loops use a private range cursor, whose
value `for var` and `for ref` bind as a variable that may change. The
binding `b` is a list loop's (`listLoop`); the program `prog` decides
whether a borrowed list may change. -/
def TyEnv.forLoop (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty)
    (byRef : Bool) (b : LoopBinding := .plain) : ForLoop :=
  match t, source with
  | .list u, .place p =>
    env.listLoop x u (.listIter u .forward) (.method p "__iter__" []) b p (env.freePlace prog p)
  | .list u, _ =>
    if byRef then
      let root := "$list" ++ toString env.vars.length
      let loop := env.listLoop x u (.listIter u .forward) (.method (.var root) "__iter__" []) b
        (Place.var root) (env.mutableAt prog source)
      { loop with setup := .refDecl root source :: loop.setup }
    else env.listLoop x u t source b
  | .listIter u _, _ =>
    env.listLoop x u t (if borrowedIterator t then iteratorOrigin true source else source)
  | _, _ =>
    let cursor := "$cursor" ++ toString env.vars.length
    let element := ((rangeType? t).map (·.elem)).getD .unknown
    let outer := env.push cursor t
    let next := b.bind x element (.call rangeNext [.place (.var cursor)])
    let inner := if b == .plain then outer.counter x element else outer.push x element
    ⟨[.decl cursor t (some source)], .call rangeMore [.place (.var cursor)], next, inner, outer⟩

end MojoGrimoire.Parse
