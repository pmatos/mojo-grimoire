import MojoGrimoire.Core.Turns

/-!
The places, expressions and statements of the core calculus.

A place starts at a variable or a location returned by a call.
Fields and subscripts select parts of it. An index is an expression.
Mojo's `p^.f` and `p^.m(…)` read a field of, or call a method on, the place
`p` reached by a transfer, which the compiler borrows instead of moving: the
place `transferred p`. So is a bare `p^` that the compiler borrows, such as
an operand of a comparison that takes it by `read` or `ref` (#84), or what a
function that returns a reference returns (#1025). Places are their own syntactic category because Mojo's argument
conventions pass some arguments as locations and others as values: a place
used as an argument is passed as a reference when the parameter's convention
is `read`, `mut` or `ref`, and read as a value otherwise.

Mojo destroys each value as soon as possible, right after its last use.
The core calculus makes destruction explicit with the statement `drop`, and
with `dropIfPresent` when a slot may have no value on that path, and
with the expression `withDrops` for a value whose last use is inside an
expression. No Mojo program contains them: elaboration inserts them, so
that running a program never has to find a value's last use. It also gives
each temporary that a returned reference may point into a hidden variable,
which `temp` fills (`tempName`).
-/

namespace MojoGrimoire.Core

/-- How a statement leaves the body of the innermost loop around it:
`break` leaves the loop, and `continue` goes on to its next test. -/
inductive LoopExit where
  | breakLoop
  | continueLoop
  deriving DecidableEq, Repr

/-- The keyword that writes the loop exit `k`. -/
def LoopExit.keyword : LoopExit → Name
  | .breakLoop => "break"
  | .continueLoop => "continue"

mutual
/-- A place: a variable `x`, a field `p.f` of a place `p`, the element
`p[i]` of a list or an array, or `p^` when a field or a method follows it
or the compiler borrows it, as an operand of a comparison that takes it
by `read`, the argument of `List[u](p^)`, the value of `_ = p^` or the
target of `ref r = p^`. The place `transferred p` cannot be changed
directly, though a method that takes `var self` consumes it and a
reference bound to it retains the mutability of `p`. -/
inductive Place where
  | var (name : Name)
  /-- The location returned by a call, evaluated at this occurrence.
  Its unique key identifies its origins during validation and liveness
  analysis. No source identifier can name it. -/
  | deref (key : Name) (call : Expr)
  | field (base : Place) (field : Name)
  | index (base : Place) (index : Expr)
  | transferred (base : Place)

/-- The expressions. `place p` uses a place: as a value, which copies it
implicitly, or as a reference argument. `transfer p` is Mojo's `p^`, which
moves the value out of `p`, and `copy p` is Mojo's explicit `p.copy()`.
`int n` is an integer literal, exact until it is given a type, and `num x`
the constant that a literal becomes when it is given one other than `Int`,
or by an explicit conversion, `Int8(5)` or `Int(5)` (#1331): only inference
makes it.
`call f args` calls the function `f` or, when `f` names a struct,
constructs it, as Mojo's `S(args)` does. `method p m args` calls the method
`m` on the place `p`, Mojo's `p.m(args)`. `list t es` is a literal of the
type `t`, a list or an array, with the elements `es`: Mojo's
`[e₁, …, eₙ]`, or `List[u]()` when it is empty. Mojo gives `[e₁, …, eₙ]`
the type `Array[u, n]` unless a list is expected where it stands; the
parser gives it the type `unknown`, which inference replaces only when a list
or an array is expected, or an `Int` for a literal `[e]` of one `Int`
made of literals and operators, which is the value of `e` (#103). `listInit u es` is Mojo's `List[u](e₁, …, eₙ)`
with at least one argument. With one, a list or an array of `u`, it is a
new list of copies of its elements (#103). A single range gives the list
of its remaining `Int`s (#121, #239). Building the list leaves the
original range unchanged. The compiler rejects more arguments
(#46) because no initializer of `List` takes its elements as arguments.
`withDrops e pre early post` performs the operation `e` and destroys the
values in the places `pre` once its operands are read, before it is
performed, those in `early` once it is done, before the temporaries that a
call borrows are destroyed, and those in `post` after them; only
elaboration inserts it. So does
`temp x e`, a temporary origin argument of a call that returns a reference:
it moves the value of `e` into the hidden variable `x` and is the place `x`,
so that the temporary lives until the reference's last use (#80).
`funRef f` is the function `f` of the program used as a value, Mojo's `f`
written with no call: a value of a function type (`Ty.fn`), and no place,
since a function lives in no memory location (#418). `callValue t c args`
calls the value of the expression `c`, of the function type `t`, Mojo's
`c(args)` where `c` is no name of a function or a struct: a variable or a
parameter, an element, a field, or any other expression. The first
operand is `c`. A computed callee runs before the arguments. For a callee
stored in a place, the call locates the place first and loads the function
after evaluating the arguments. It passes them as `t` says, which may take
as `var` or `mut` what the function called takes `read`. As parsed, `t` is
`unknown`; inference gives it the type of `c`, as it gives a list literal
its type. -/
inductive Expr where
  | int (value : Int)
  | num (value : Number)
  | bool (value : Bool)
  | str (value : String)
  | place (p : Place)
  | transfer (p : Place)
  | copy (p : Place)
  | call (callee : Name) (args : List Expr)
  | method (receiver : Place) (name : Name) (args : List Expr)
  | unary (op : UnOp) (arg : Expr)
  | binary (op : BinOp) (lhs rhs : Expr)
  | list (ty : Ty) (elems : List Expr)
  | listInit (elem : Ty) (args : List Expr)
  | withDrops (e : Expr) (pre early post : List Place)
  | temp (name : Name) (value : Expr)
  | funRef (name : Name)
  | callValue (ty : Ty) (callee : Expr) (args : List Expr)
end

/-- The statements. `decl x t e` is Mojo's `var x: t = e`, or `var x: t`
when `e` is absent. `ifElse` and `whileLoop` hold blocks, sequences of
statements; an `if` with no `else` has an empty else block. `ret` is
`return`, with or without a value. `refDecl x e` is Mojo's `ref x = e`,
which binds `x` to the location that `e` names: a place, or a call that
returns a reference. `discard e` is Mojo's `_ = e`: it evaluates `e` and
destroys the value it gives, if any, after the values that its operation
last uses; a place, or a call that returns a reference, is
only located, neither copied nor moved (#250). `loopExit k` is Mojo's
`break` or `continue` (#276). `drop p` destroys the value
in `p`; `dropIfPresent p` cleans up that slot if it holds a value. Both
are inserted by elaboration. -/
inductive Stmt where
  | pass
  | decl (name : Name) (ty : Ty) (init : Option Expr)
  | refDecl (name : Name) (target : Expr)
  | assign (target : Place) (value : Expr)
  | expr (e : Expr)
  | discard (e : Expr)
  | print (args : List Expr)
  | ifElse (cond : Expr) (thenBlock elseBlock : List Stmt)
  | whileLoop (cond : Expr) (body : List Stmt)
  | ret (value : Option Expr)
  | loopExit (k : LoopExit)
  | drop (p : Place)
  /-- Cleans up a slot whose last use may leave it empty on this path. -/
  | dropIfPresent (p : Place)

mutual
/-- The calls that locate a place, inner calls first. Each occurrence
has its own key even when two calls have identical source text. -/
def Place.refCalls : Place → List (Name × Expr) → List (Name × Expr)
  | .var _, tail => tail
  | .deref x e, tail => e.refCalls ((x, e) :: tail)
  | .field p _, tail | .transferred p, tail => p.refCalls tail
  | .index p i, tail => p.refCalls (i.refCalls tail)

/-- The reference calls at the roots of places in an expression, followed by the tail. -/
def Expr.refCalls : Expr → List (Name × Expr) → List (Name × Expr)
  | .place p, tail | .transfer p, tail | .copy p, tail => p.refCalls tail
  | .method p _ es, tail => p.refCalls (refCallsIn es tail)
  | .call _ es, tail | .list _ es, tail | .listInit _ es, tail => refCallsIn es tail
  | .callValue _ c es, tail => c.refCalls (refCallsIn es tail)
  | .unary _ a, tail | .temp _ a, tail | .withDrops a .., tail => a.refCalls tail
  | .binary _ a b, tail => a.refCalls (b.refCalls tail)
  | .int _, tail | .num _, tail | .bool _, tail | .str _, tail | .funRef _, tail => tail

/-- The reference calls in each operand, in operand order, followed by the tail. -/
def refCallsIn : List Expr → List (Name × Expr) → List (Name × Expr)
  | [], tail => tail
  | e :: es, tail => e.refCalls (refCallsIn es tail)
end

/-- The reference calls of a statement, excluding its nested blocks.
These supply static origins only. Evaluation follows the expression. -/
def Stmt.refCalls : Stmt → List (Name × Expr)
  | .decl _ _ (some e) | .ret (some e) | .refDecl _ e | .expr e | .discard e
  | .ifElse e .. | .whileLoop e _ => e.refCalls []
  | .assign p e => p.refCalls (e.refCalls [])
  | .print args => refCallsIn args []
  | _ => []

/-- The hidden variable of the `k`th temporary of a function body that
elaboration names (`Expr.temp`). No name of a program holds `%`, so none
is a variable of the program. -/
def tempName (k : Nat) : Name := "%" ++ toString k

/-- Whether `x` is the hidden variable of a temporary (`tempName`). -/
def isTempName (x : Name) : Bool := x.startsWith "%"

/-- The variable `x` moved out at its last use, which only elaboration
writes: the value of `x`, with `x` dying as it is read, which the
destination takes instead of a copy (#1594). -/
def movedOf (x : Name) : Expr := .withDrops (.place (.var x)) [.var x] [] []

/-- The variable that `e` moves out at its last use (`movedOf`). -/
def Expr.movedVar? : Expr → Option Name
  | .withDrops (.place (.var x)) [.var y] [] [] => if x == y then some x else none
  | _ => none

theorem movedVar?_movedOf (x : Name) : (movedOf x).movedVar? = some x := by
  simp [Expr.movedVar?, movedOf]

/-- The value `e`, copied into the variable `y`, which dies at once: only
elaboration writes it, for a copy that is not made (#1594). -/
def unmadeOf (y : Name) (e : Expr) : Expr := .withDrops e [.var y] [] [.var y]

/-- The value that the call `e` gives the new variable `y`, which dies at
once: only elaboration writes it. The value dies as the call ends, before
the temporaries that the call borrowed (#1592). -/
def unreadOf (y : Name) (e : Expr) : Expr := .withDrops e [.var y] [.var y] []

/-- The statement that reads the value which the variable `y` is not given:
`_ = e` for a copy that is not made (`unmadeOf`), and the call `e` as a
statement of its own for its unread result (`unreadOf`). -/
def Expr.unmade? (y : Name) : Expr → Option Stmt
  | .withDrops e [.var x] [] [.var z] => if x == y && z == y then some (.discard e) else none
  | .withDrops e [.var x] [.var z] [] => if x == y && z == y then some (.expr e) else none
  | _ => none

/-- The name of the variable that holds the value of a `return` while the
cleanups on its way out of the function run (#1460). -/
def resultName : Name := "$result"

/-- The variable that the statement `s` gives no value (`Expr.unmade?`),
the statement that reads the value, and what is left of `s`. -/
def Stmt.unmade? : Stmt → Option (Name × Stmt × Stmt)
  | .decl y t (some e) => (e.unmade? y).map (y, ·, .decl y t none)
  | .assign (.var y) e => (e.unmade? y).map (y, ·, .pass)
  | .ret (some e) => (e.unmade? resultName).map (resultName, ·, .ret none)
  | _ => none

/-- The operand `e`, a place or a call that returns a reference, copied in
its turn among the operands of an operation, a copy right after which `drops`
die: only elaboration writes it, where the copy is the last use of the
variables that hold what it reads. No other expression names a death twice. -/
def dyingAfter (e : Expr) (drops : List Place) : Expr :=
  .withDrops (.withDrops e [] [] drops) [] [] drops

/-- What `e` copies before the places that then die (`dyingAfter`). -/
def Expr.dyingAfter? : Expr → Option (Expr × List Place)
  | .withDrops (.withDrops e [] [] (d :: ds)) [] [] (_ :: _) => some (e, d :: ds)
  | _ => none

/-- The place `x^` at the head of the places that die once the operands of a
call of a method are read: the receiver, the variable `x`, does not die but
moves into the call's `self`. Only elaboration writes it, where the call is
the last use of `x`. -/
def takenReceiver (x : Name) : Place := .transferred (.var x)

/-- Whether the place `p` is the whole of the hidden variable `x` that holds
the value a call returns. -/
def Place.heldIn (p : Place) (x : Name) : Bool :=
  match p with
  | .var y | .deref _ (.temp y _) => x == y
  | _ => false

/-- The variable that the call of a method `e`, which destroys the places
`pre` once its operands are read, moves into its `self` (`takenReceiver`),
the call with `x^` as its receiver, and what is left of `pre`. The receiver
may be the hidden variable that holds a value (`Place.heldIn`). -/
def Expr.takenReceiver? (e : Expr) (pre : List Place) : Option (Expr × List Place) :=
  match e, pre with
  | .method p m es, .transferred (.var y) :: ds =>
    if p.heldIn y then some (.method (.transferred p) m es, ds) else none
  | _, _ => none

/-- The expression `e`, but a variable moved out at its last use
(`movedOf x`) as the transfer `x^`, and a receiver that moves there
(`takenReceiver`) as one too, which they are evaluated as. -/
def Expr.asTransfer (e : Expr) : Expr :=
  match e with
  | .withDrops (.place (.var x)) [.var y] [] [] => if x == y then .transfer (.var x) else e
  | .withDrops op pre early post =>
    match op.takenReceiver? pre with
    | some (op, pre) => .withDrops op pre early post
    | none => e
  | e => e

/-- A raw `for` head, containing its iterable. -/
@[match_pattern] def forHeader : Name := "$for"

/-- How a `for` binds each element: by its name alone, as a variable of
its own (`for var`), or as a reference (`for ref`). -/
inductive LoopBinding where
  | plain
  | var
  | ref
  deriving DecidableEq, Repr

/-- The raw `for` head of a loop that binds each element as `b` does. -/
def LoopBinding.header : LoopBinding → Name
  | .plain => forHeader
  | .var => "$for var"
  | .ref => "$for ref"

/-- The binding of the raw `for` head named `f`, if it is one. -/
def loopBinding? (f : Name) : Option LoopBinding :=
  [LoopBinding.plain, .var, .ref].find? (·.header == f)

/-- The keyword, with its space, that writes the binding `b` before the
loop's name: none for a plain one. -/
def LoopBinding.keyword : LoopBinding → String
  | .plain => ""
  | .var => "var "
  | .ref => "ref "

/-- The statements that bind the name `x`, of type `t`, to the next value
`e` of a range or of an owned traversal: a declaration with `e`, a name
that may not change, or for `for var` and `for ref` a declaration and then
an assignment, a variable of its own (#1594). -/
def LoopBinding.bind (b : LoopBinding) (x : Name) (t : Ty) (e : Expr) : List Stmt :=
  if b == .plain || x == "_" then [.decl x t (some e)] else [.decl x t none, .assign (.var x) e]

/-- Test a cursor for a remaining element. -/
@[match_pattern] def rangeMore : Name := "$rangeMore"

/-- Take an element and advance the cursor. -/
@[match_pattern] def rangeNext : Name := "$rangeNext"

mutual
/-- The hidden variables of the temporaries in the expression `e`, in the
order they are filled, as `e` is evaluated: those inside a temporary's
value before its own. -/
def tempsIn : Expr → List Place
  | .temp x e => tempsIn e ++ [.var x]
  | .call _ args | .list _ args | .listInit _ args => tempsList args
  | .method p _ args => rootTemps p ++ tempsList args
  | .unary _ a | .withDrops a _ _ _ => tempsIn a
  | .binary _ a b => tempsIn a ++ tempsIn b
  | .callValue _ c args => tempsIn c ++ tempsList args
  | .place p | .transfer p | .copy p => rootTemps p
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []

/-- A receiver's borrowed temporaries belong to this operand. Each
subscript manages the temporaries made inside its own index. -/
def rootTemps : Place → List Place
  | .var _ => []
  | .deref _ e => tempsIn e
  | .field p _ | .index p _ | .transferred p => rootTemps p

/-- The hidden variables of the temporaries in the expressions `es`, in the
order they are filled. -/
def tempsList : List Expr → List Place
  | [] => []
  | e :: es => tempsIn e ++ tempsList es
end

/-- The callee of a call of the method `m` of the struct `s` as a
function, written `s.m`, which takes the receiver as its first argument,
as Mojo's `S.m(r, …)` does. Inference makes such a call of an operator
or a call whose operand is a struct that declares the method (#191). With `reflected`, written `~s.m`, its first two
parameters are swapped: a reflected operator, such as `a + b` that
calls `b.__radd__(a)`, evaluates its operands left to right and passes
the right one as the receiver. No name of a program holds `.` or `~`,
so no such callee names a function or a struct. -/
def methodCallee (s m : Name) (reflected : Bool := false) : Name :=
  (if reflected then "~" else "") ++ s ++ "." ++ m

/-- The parts of the name `g` between its dots outside brackets. -/
def dotParts (g : Name) : List String :=
  let step := fun (depth, part, parts) c =>
    if c == '.' && depth == 0 then (0, [], part :: parts)
    else (if c == '[' then depth + 1 else if c == ']' then depth - 1 else depth, c :: part, parts)
  let (_, part, parts) := g.toList.foldl step (0, ([] : List Char), ([] : List (List Char)))
  (part :: parts).reverse.map (String.ofList ·.reverse)

/-- The struct and the method that the callee `f` names, and whether it is
reflected, when it is a `methodCallee`, whatever its arguments' turns
(`turnedCallee`). -/
def calleeMethod (f : Name) : Option (Name × Name × Bool) :=
  let f := calleeName f
  let (reflected, g) := if f.startsWith "~" then (true, (f.drop 1).toString) else (false, f)
  -- The brackets of a type, `SIMD[DType.int8, 4]`, may hold dots.
  match if g.contains '[' then dotParts g else g.splitOn "." with
  | [s, m] => some (s, m, reflected)
  | _ => none

/-- Whether the callee `f` is the setter that `q[i] = e` calls. A call of it
that a program writes stays a method call, and so does one whose arguments
have turns. A name that does not end so is told apart without splitting it. -/
def setterCallee (f : Name) : Bool :=
  f.endsWith ".__setitem__" && (calleeTurns f).1.isEmpty &&
    (calleeMethod f).any fun (_, m, reflected) => m == "__setitem__" && !reflected

/-- Whether the callee `f` is the reflected method that an operator calls on
its right operand. -/
def reflectedCallee (f : Name) : Bool :=
  (calleeMethod f).any (·.2.2)

/-- The turns of the operands of a call of `f`: those of its arguments
(`calleeTurns`), or of the operands of a reflected operator, whose method
takes the right one first; none when each stands in its parameter's place. -/
def operandTurns (f : Name) : List Nat :=
  if reflectedCallee f then [1, 0] else (calleeTurns f).1

/-- The in-place operator methods, including those whose operator syntax
is outside the subset (#200). -/
def inPlaceOperator (m : Name) : Bool :=
  ["__iadd__", "__isub__", "__imul__", "__itruediv__", "__ifloordiv__", "__imod__",
    "__ipow__", "__imatmul__", "__ilshift__", "__irshift__", "__iand__", "__ixor__",
    "__ior__"].contains m

/-- Whether the callee `f` is the in-place method of a struct that an
operator such as `p += e` calls: its receiver must be a place that may
change, whatever the convention of its `self`. -/
def inPlaceCallee (f : Name) : Bool :=
  (calleeMethod f).any fun (_, m, reflected) =>
    inPlaceOperator m && !reflected

/-- The struct whose `__bool__` the expression `e` calls, and the operand it
tests, when `e` is such a call, which inference makes to test a struct
operand of `and`, `or` or `not`. -/
def boolTest : Expr → Option (Name × Expr)
  | .call f [e] => match calleeMethod f with
    | some (s, "__bool__", false) => some (s, e)
    | _ => none
  | _ => none

end MojoGrimoire.Core
