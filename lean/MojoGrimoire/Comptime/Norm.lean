import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Print.Expr
import MojoGrimoire.Core.MlirNames

/-!
The normal form of a value of compile-time code, which tells when two values
are the same, and what is known of one before anything is computed.

Whether `P[a]` and `P[b]` are one type, and which branches of an `if` can be
taken, is decided for parameters whose values are not known. The normal form
of an `Int` is a polynomial in them: `+`, `-` and `*` are computed, wrapping
as `Int` does, and so are the bitwise operators on numbers. Every other
operation is opaque: it equals only the same operation on equal values, so
`7 // 2` is not 3 for an `Int`. On literals every operator is computed. A
condition is known when its normal form is `True` or `False`
(`tests/sweep/comptime-params/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core

/-- A polynomial: the coefficient of each product of names, products and
names in order. No coefficient is zero. The product of no names holds the
constant. -/
abbrev Poly := List (List String × Int)

/-- A normal form: an integer, exact for a literal, which has no kind, a
truth value, a float literal, or anything else, by a text that only equal
values share. -/
inductive Norm where
  | int (kind : Option IntKind) (p : Poly)
  | bool (b : Bool)
  | float (x : FloatNumber)
  | other (key : String)
  deriving DecidableEq

/-- The polynomial `n`. -/
def Poly.const (n : Int) : Poly := if n == 0 then [] else [([], n)]

/-- The value of a polynomial with no names. -/
def Poly.const? : Poly → Option Int
  | [] => some 0
  | [([], n)] => some n
  | _ => none

/-- The integer `n` of the kind `k`: exact for a literal. -/
def wrapTo (k : Option IntKind) (n : Int) : Int :=
  k.elim n fun k => (ScalarInt.ofInt k n).toInt

/-- Adds the term `c * xs` to a polynomial. -/
def Poly.addTerm (k : Option IntKind) (xs : List String) (c : Int) : Poly → Poly
  | [] => if wrapTo k c == 0 then [] else [(xs, wrapTo k c)]
  | (ys, d) :: p =>
    if xs == ys then
      let c := wrapTo k (c + d)
      if c == 0 then p else (ys, c) :: p
    else if xs < ys then
      if wrapTo k c == 0 then (ys, d) :: p else (xs, wrapTo k c) :: (ys, d) :: p
    else (ys, d) :: Poly.addTerm k xs c p

/-- The sum of `p` and `c * q`. -/
def Poly.addScaled (k : Option IntKind) (c : Int) (p q : Poly) : Poly :=
  q.foldl (fun p (xs, d) => Poly.addTerm k xs (c * d) p) p

/-- The product of two polynomials. -/
def Poly.mul (k : Option IntKind) (p q : Poly) : Poly :=
  p.foldl (init := []) fun r (xs, c) =>
    q.foldl (fun r (ys, d) => Poly.addTerm k ((xs ++ ys).mergeSort (· ≤ ·)) (c * d) r) r

/-- The text of a polynomial. -/
def Poly.text (p : Poly) : String :=
  if p.isEmpty then "0" else
  " + ".intercalate <| p.map fun (xs, c) =>
    if xs.isEmpty then toString c else
    let product := " * ".intercalate xs
    if c == 1 then product else s!"{product} * {c}"

/-- The text of a normal form, which only equal values share. -/
def Norm.key : Norm → String
  | .int _ p => p.text
  | .bool b => if b then "True" else "False"
  | .float x => reprStr x
  | .other s => s

/-- The integer that a normal form is, if it is known. -/
def Norm.int? : Norm → Option Int
  | .int _ p => p.const?
  | _ => none

/-- The truth value that a normal form is, if it is known. -/
def Norm.truth? : Norm → Option Bool
  | .bool b => some b
  | .int _ p => p.const?.map (· != 0)
  | _ => none

/-- An integer of the kind `k` that nothing is known of but its text. -/
def Norm.atom (k : IntKind) (key : String) : Norm := .int (some k) [([key], 1)]

/-- The kind of the result of an operation on integers of these kinds: a
literal takes the kind of the other. -/
def joinKinds : Option IntKind → Option IntKind → Option IntKind
  | none, k => k
  | k, _ => k

/-- The spelling of a binary operator in the text of an opaque value. -/
def opText (op : BinOp) : String := reprStr op

/-- The normal form of a binary operation on numbers of the kind `k`, one of
them no literal. -/
def intOperation (k : IntKind) (op : BinOp) (p q : Poly) : Norm :=
  let both := do return (← p.const?, ← q.const?)
  let kind := some k
  let other : Norm := .atom k s!"({p.text} {opText op} {q.text})"
  -- Only an `Int` is a polynomial: another kind is computed when known.
  let polynomial := k == .int || both.isSome
  let commuted (unit absorbed : Option Int) : Norm :=
    match both with
    | some (a, b) => match Parse.foldIntegers op a b with
      | some (.int n, _) => .int kind (.const (wrapTo kind n))
      | _ => other
    | none =>
      if p == q && op != .bitXor then .int kind p
      else if absorbed.isSome && (p.const? == absorbed || q.const? == absorbed) then
        .int kind (.const (absorbed.getD 0))
      else if unit.isSome && p.const? == unit then .int kind q
      else if unit.isSome && q.const? == unit then .int kind p
      else
        let (a, b) := if p.text ≤ q.text then (p, q) else (q, p)
        .atom k s!"({a.text} {opText op} {b.text})"
  match op with
  | .add => if polynomial then .int kind (Poly.addScaled kind 1 p q) else other
  | .sub => if polynomial then .int kind (Poly.addScaled kind (-1) p q) else other
  | .mul => if polynomial then .int kind (Poly.mul kind p q) else other
  -- `/` cuts off the fraction, unless both are literals, which are exact.
  | .div => match both with
    | some (a, b) => if b == 0 then other else .int kind (.const (wrapTo kind (a.tdiv b)))
    | none => other
  | .shiftLeft => match q.const? with
    -- A count outside the width leaves no bit.
    | some n => if !polynomial then other
      else .int kind (if 0 ≤ n && n < 64 then Poly.mul kind p (.const (2 ^ n.toNat)) else .const 0)
    | none => other
  | .shiftRight => match both with
    | some (a, n) => if 0 ≤ n && n < 64 then .int kind (.const (a.fdiv (2 ^ n.toNat))) else other
    | none => if q.const? == some 0 then .int kind p else other
  | .bitAnd => commuted none (some 0)
  | .bitOr => commuted (some 0) none
  | .bitXor => commuted (some 0) none
  | _ => other

/-- The normal form of a comparison of integers. -/
def intComparison (op : BinOp) (p q : Poly) : Norm :=
  match p.const?, q.const? with
  | some a, some b => .bool (Check.comparison op a b)
  | _, _ =>
    if p == q && op == .eq then .bool true else .other s!"({p.text} {opText op} {q.text})"

/-- The normal form of a comparison of float literals, if it has one. -/
def floatComparison? (op : BinOp) (x y : Norm) : Option Bool := do
  let num : Norm → Option Expr
    | .float x => some (.num (.literal x))
    | .int none p => p.const?.map .int
    | _ => none
  let rat : Expr → Option Rat
    | .num (.literal (.finite q)) => some q
    | .int n => some n
    | _ => none
  let a ← rat (← num x)
  let b ← rat (← num y)
  match op with
  | .lt => some (a < b) | .le => some (a ≤ b) | .gt => some (b < a)
  | .ge => some (b ≤ a) | .eq => some (a == b) | .ne => some (a != b)
  | _ => none

/-- The normal form of an operation on literals of which one is a float
literal: they are computed as exact numbers. -/
def floatOperation? (op : BinOp) (x y : Norm) : Option FloatNumber := do
  let rat : Norm → Option Rat
    | .float (.finite q) => some q
    | .int none p => p.const?.map (·)
    | _ => none
  let a ← rat x
  let b ← rat y
  match op with
  | .add => some (.finite (a + b))
  | .sub => some (.finite (a - b))
  | .mul => some (.finite (a * b))
  | .div => if b == 0 then none else some (.finite (a / b))
  | _ => none

/-- The normal form of the binary operation `op`. -/
def binaryNorm (op : BinOp) (a b : Norm) : Norm :=
  let other : Norm := .other s!"({a.key} {opText op} {b.key})"
  match a, b with
  | .int j p, .int k q =>
    if Check.compares op then intComparison op p q else
    match joinKinds j k with
    | some k => intOperation k op p q
    | none => match p.const?, q.const? with
      | some m, some n => match Parse.foldIntegers op m n with
        | some (.int r, _) => .int none (.const r)
        | some (.num (.literal x), _) => .float x
        | _ => other
      | _, _ => other
  | .bool a, .bool b => match op with
    | .eq => .bool (a == b)
    | .ne | .bitXor => .bool (a != b)
    | .bitAnd => .bool (a && b)
    | .bitOr => .bool (a || b)
    | _ => other
  -- What is no number of a known kind, such as the result of a call, is an
  -- `Int` next to one.
  | .int j p, .other k => if Check.compares op then intComparison op p [([k], 1)] else
    intOperation (j.getD .int) op p [([k], 1)]
  | .other k, .int j p => if Check.compares op then intComparison op [([k], 1)] p else
    intOperation (j.getD .int) op [([k], 1)] p
  -- The same function gives the same value for equal arguments.
  | .other j, .other k =>
    if op == .eq && j == k && j.endsWith ")" && (j.toList.head?.any fun c => c.isAlpha || c == '_') then .bool true
    else other
  | _, _ => match floatComparison? op a b, floatOperation? op a b with
    | some r, _ => .bool r
    | _, some x => .float x
    | _, _ => other

/-- The normal form of the unary operation `op`. -/
def unaryNorm (op : UnOp) (a : Norm) : Norm :=
  match op, a with
  | .not, a => match a.truth?, a with
    | some b, _ => .bool !b
    | none, a => .other s!"not {a.key}"
  | .pos, a => a
  | .neg, .float x => .float x.neg
  | .neg, .int k p => match p.const?, k with
    | some n, k => .int k (.const (wrapTo k (-n)))
    | none, some k => .atom k s!"-({p.text})"
    | none, none => .other s!"-({p.text})"
  | .invert, .int k p => match p.const?, p, k with
    | some n, _, k => .int k (.const (wrapTo k (-n - 1)))
    | none, [([x], 1)], some k => match x.dropPrefix? "~" with
      | some y => .atom k y.toString
      | none => .atom k ("~" ++ x)
    | none, _, some k => .atom k s!"~({p.text})"
    | none, _, none => .other s!"~({p.text})"
  | op, a => .other s!"{reprStr op} {a.key}"

/-- The value `a` converted to the type of name `f`: a literal gets the type,
and a value of it stays as it is. -/
def convertedNorm (f : Name) (a : Norm) : Norm :=
  let other : Norm := match IntKind.ofName? f with
    | some k => .atom k s!"{f}({a.key})"
    | none => .other s!"{f}({a.key})"
  match IntKind.ofName? f, a with
  -- What a number is in a type that is not known is not known either.
  | some (.param _), a => .other s!"{f}({a.key})"
  | some k, .int none p => match p.const? with
    | some n => .int (some k) (.const (wrapTo (some k) n))
    | none => other
  | some k, .int (some j) p => if j == k then .int (some k) p else other
  | none, .bool b => if f == "Bool" then .bool b else other
  | _, _ => other

/-- Whether a call of `f` gives an index as a number, or a number as an index, which have the same normal form. -/
def turnsIndex (f : Name) : Bool := f == machineIndexName || f == indexValueName || f == mlirValueOf

/-- The normal form of the index or the number that `a` is the other of. -/
def indexNorm (a : Norm) : Norm :=
  match a with
  | .other k => .atom .int k
  | a => convertedNorm "Int" a

/-- The normal form that `x` and `y` share, if they have one: a literal takes
the type of the other. -/
def sameNorm? : Norm → Norm → Option Norm
  | .int j p, .int k q =>
    if p == q && (j == k || j.isNone || k.isNone) then some (.int (joinKinds j k) p) else none
  | x, y => if x == y then some x else none

mutual
/-- The normal form of the expression `e`, in which `table` gives that of
each constant and parameter by the name of the call that stands for it. In
the condition of an `if` of the running program, for which `running` holds,
`and`, `or` and a conditional expression are not known, and in compile-time
code only when their left side is. -/
def norm (table : Name → Option Norm) (running : Bool) : Expr → Norm
  | .int n => .int none (.const n)
  | .num (.int x) => if x.kind.isParam then .other s!"{x.kind.name}({x.toInt})" else .int (some x.kind) (.const x.toInt)
  | .num (.literal x) => .float x
  | .bool b => .bool b
  | .unary op a => unaryNorm op (norm table running a)
  | .binary .and a b =>
    let x := norm table false a
    let y := norm table false b
    match running, x.truth? with
    | false, some false => x
    | false, some true => y
    | _, _ => .other s!"({x.key} and {y.key})"
  | .binary .or a b =>
    let x := norm table false a
    let y := norm table false b
    match running, x.truth? with
    | false, some true => x
    | false, some false => y
    | _, _ => .other s!"({x.key} or {y.key})"
  | .binary op a b => binaryNorm op (norm table running a) (norm table running b)
  | .call f args => match table f, args with
    | some n, [] => n
    | _, [a] =>
      let x := norm table running a
      if turnsIndex f then indexNorm x else
      if (IntKind.ofName? f).isSome || f == "Bool" then convertedNorm f x else .other s!"{f}({x.key})"
    | _, [c, a, b] =>
      let c := norm table false c
      let x := norm table false a
      let y := norm table false b
      if f == condCall then
        if running then .other s!"({x.key} if {c.key} else {y.key})" else
        match c.truth? with
        | some c => if c then x else y
        | none => (sameNorm? x y).getD (.other s!"({x.key} if {c.key} else {y.key})")
      else .other s!"{f}({c.key}, {x.key}, {y.key})"
    | _, args => .other s!"{f}({normKeys table args})"
  | .method (.deref _ (.str s)) "byte_length" [] => .int (some .int) (.const s.utf8ByteSize)
  | .method (.deref _ e) "__mlir_index__" [] => indexNorm (norm table running e)
  | .method p m args => .other s!"{placeKey table p}.{m}({normKeys table args})"
  | .place p => .other (placeKey table p)
  | .list _ es => .other s!"[{normKeys table es}]"
  | e => .other (Print.exprText 0 e)

/-- The texts of the normal forms of the expressions `es`. -/
def normKeys (table : Name → Option Norm) : List Expr → String
  | [] => ""
  | e :: es => (norm table false e).key ++ ", " ++ normKeys table es

/-- The text of a place, in which each expression stands as its normal form. -/
def placeKey (table : Name → Option Norm) : Place → String
  | .var x => x
  | .field p k => s!"{placeKey table p}.{k}"
  | .index p i => s!"{placeKey table p}[{(norm table false i).key}]"
  | .transferred p => placeKey table p
  | .deref _ e => (norm table false e).key
end

/-- The normal form of an expression with no names of compile-time code. -/
def plainNorm (e : Expr) (running : Bool := false) : Norm := norm (fun _ => none) running e

/-- Whether the value of `e` is no number that its normal form tells: a value that a condition chooses, or an
operation on a value of a struct, of those that `isStruct` tells, whose method runs. -/
def runsMethod (isStruct : Name → Bool) : Expr → Bool
  | .call f _ => f == "$if" || isStruct f
  | .unary _ a => runsMethod isStruct a
  | .binary _ a b => runsMethod isStruct a || runsMethod isStruct b
  | _ => false

end MojoGrimoire.Comptime
