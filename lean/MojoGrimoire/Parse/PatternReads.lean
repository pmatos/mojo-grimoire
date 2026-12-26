import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.ListPatterns
import MojoGrimoire.Parse.InferExpr

/-!
The tests of a pattern, and when it reads the parts that it looks at (#1810).

A part of the subject is a place, which a test looks at where it is. Only the
elements of a struct with a getter are made by reading them, and the program can
see when. A pattern reads such an element where a test first looks at it, or a
name stands for it, and keeps it until its last use, as a variable would, so `_`
reads nothing. What an alternative of `|` reads is gone after it: `1 | 2` reads
the element for each of its two literals.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What tests of one part share: they ask which case it has, or whether it
equals a literal. -/
inductive TestKey where
  | case (c : Name)
  | literal (e : Expr)
  deriving BEq

/-- One test of a pattern: the condition `test` on the place `part`, which
neighbouring cases may share when it has a key; or alternatives, of which the
first that matches is chosen, and remembered in the hidden variable numbered
`choice`, if there is one. `reads` is no question: the value `e` is made at that
point, and the hidden variable `h` holds it, or refers to it when `ref` holds. -/
inductive PatternTest where
  | holds (part : Place) (key : Option TestKey) (test : Expr)
  | either (choice : Option Nat) (p q : List PatternTest)
  | reads (h : Name) (e : Expr) (ref : Bool)

/-- The names of a pattern in the case that the hidden variables of its
alternatives have the values `chosen`. -/
structure PartChoice where
  chosen : List (Nat × Bool) := []
  parts : List Part := []

/-- Which values a pattern matches, as far as coverage looks at it: all, those
of one case, those whose parts each match, or those of either of two. `some`
stands for values that no case tells apart, `within c` for some of those of the
case `c`, and `literal e` for those equal to the literal `e`. -/
inductive Matched where
  | all
  | some
  | within (c : Name)
  | literal (e : Expr)
  | case (c : Name)
  | parts (ps : List Matched)
  | either (p q : Matched)

/-- Whether the expression `e` is a literal that a pattern can be. -/
def isLiteral (e : Expr) : Bool :=
  (constantArg e || e matches .str _ | .unary .neg (.num _)) && !(e matches .call ..)

/-- Whether neighbouring cases share the test for the literal `e`: a negative
number is tested by itself. -/
def isShared : Expr → Bool
  | .int n => 0 ≤ n
  | .unary .. => false
  | _ => true

mutual
/-- The test, where a question about the subject in `p` is one about the
literal `value`, if the subject is one: a literal compares with other values
than a number or a string that a variable holds. -/
def PatternTest.literally (p : Place) (value : Option Expr) : PatternTest → PatternTest
  | .holds q k e => match value, e with
    | some v, .binary .eq (.place r) x => .holds q k (if r == p && isLiteral v then .binary .eq v x else e)
    | _, _ => .holds q k e
  | .either n ps qs => .either n (PatternTest.allLiterally p value ps) (PatternTest.allLiterally p value qs)
  | t => t

/-- `PatternTest.literally` for each of the tests. -/
def PatternTest.allLiterally (p : Place) (value : Option Expr) : List PatternTest → List PatternTest
  | [] => []
  | t :: ts => t.literally p value :: PatternTest.allLiterally p value ts
end

/-- The test of the place `p` that always fails. -/
def testNever (p : Place) : PatternTest := .holds p none (.bool false)

/-- What a pattern means for a subject. -/
structure PatternMeaning where
  tests : List PatternTest := []
  names : List PartChoice := [{}]
  matched : Matched := .all

/-- The analysis of a pattern: whether an element that a getter makes is held
where the pattern reads it (`Reach`), the number of hidden variables so far, and
what is wrong with the pattern, if anything is. -/
abbrev PatternM := ReaderT Bool (StateT Nat (Except CaseFault))

/-- The names of two patterns that both match. -/
def bothNames (ps qs : List PartChoice) : List PartChoice :=
  ps.flatMap fun p => qs.map fun q => ⟨p.chosen ++ q.chosen, p.parts ++ q.parts⟩

/-- The tests `ts`, none of which other cases share. -/
def unshared (ts : List PatternTest) : List PatternTest :=
  ts.map fun
    | .holds p _ e => .holds p none e
    | t => t

/-- How a pattern reaches a part of the subject, which says what a name for it
is. A name for the `whole` subject, or for a field of it, does not use the
subject, and one for an `element`, or for what a case holds, does. An element
that the getter of a struct gives, and what the `*` of a pattern takes, is
`read`: the hidden variable `h` holds the value `e`, or refers to it where that
is not `new`, and `all` tells it from its parts. -/
inductive Reach where
  | whole
  | element
  | read (h : Name) (e : Expr) (new all : Bool)

/-- How a pattern reaches the fields of what it reaches so. -/
def Reach.field : Reach → Reach
  | .read h e new _ => .read h e new false
  | r => r

/-- How a pattern reaches the elements of what it reaches so, or what a case of
that holds. -/
def Reach.inside : Reach → Reach
  | .read h e new _ => .read h e new false
  | _ => .element

/-- What the pattern that is the name `x` means for the value of the type `t` at
`p`. A name reads its part as a test does (`PatternTest.read`). No `ref x` can be
bound to a new value that is used by value. -/
def Reach.named (prog : Program) (r : Reach) (x : BindingKind × Nat) (p : Place) (t : Ty) :
    PatternM PatternMeaning := do
  let part : Part := { index := x.2, kind := x.1, place := p, ty := t, element := r matches .element }
  let .read h e new all := r | return { names := [{ parts := [part] }] }
  if x.1 == .ref && new && byValueIn prog t then throw .unreferable
  pure { tests := [.reads h e (!new)], names := [{ parts := [{ part with made := new && all }] }] }

/-- A new hidden variable for what a pattern reads. -/
def hiddenRead : PatternM Name := do
  let n ← get
  set (n + 1)
  pure ("$read" ++ toString n)

/-- Whether the inferred expression `e` is a new value, and neither a place nor
a call that returns a reference. -/
def TyEnv.makesNew (env : TyEnv) (prog : Program) (e : Expr) : Bool :=
  match e with
  | .place _ | .transfer _ => false
  | e => !env.refResult prog e

/-- Whether a new value of the type `t` lasts for one use: a tuple, or an
`Optional`, of values that are all used by value. `fuel` bounds how deep it
nests. -/
def usedOnce (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, t =>
    let plain (u : Ty) : Bool := byValueIn prog u || usedOnce prog fuel u
    match heldTy? prog t, tupleTypes? prog t with
    | some u, _ => plain u
    | none, some ts => ts.all plain
    | none, none => false

/-- The variable in which the place lies. -/
def placeRoot? : Place → Option Name
  | .var x => some x
  | .field p _ | .index p _ | .transferred p => placeRoot? p
  | .deref .. => none

/-- The place `p` with `q` for the variable `h` in which it lies. -/
def placedIn (h : Name) (q : Place) : Place → Place
  | .var x => if x == h then q else .var x
  | .field p f => .field (placedIn h q p) f
  | .index p i => .index (placedIn h q p) i
  | p => p

/-- Whether the test `t` looks into the variable `h`. -/
def PatternTest.looksInto (h : Name) : PatternTest → Bool
  | .holds p _ _ => placeRoot? p == some h
  | .reads x e _ => x == h || (match e with | .place p => placeRoot? p == some h | _ => false)
  | .either .. => false

/-- Whether one of the tests `ts` stands for a name of what `h` holds. -/
def namesRead (h : Name) (ts : List PatternTest) : Bool :=
  ts.any fun | .reads x _ _ => x == h | _ => false

mutual
/-- The test `t` of a pattern for the value `e` that the hidden variable `h`
holds, with the reading of the value where it is first looked at, and whether it
is read after the test. `read` says whether it was before, and `once` whether it
lasts for one use. What an alternative reads is gone after it, and so a later
test reads the value again, and no name can stand for it. A reference that an
alternative names is read before. -/
def PatternTest.reading (h : Name) (e : Expr) (ref once read : Bool) :
    PatternTest → Except CaseFault (List PatternTest × Bool)
  | .either n ps qs => do
    let named := namesRead h ps || namesRead h qs
    if named && !read && !ref then throw .unset
    let first := named && !read
    let ps ← PatternTest.allReading h e ref once (read || first) ps
    let qs ← PatternTest.allReading h e ref once (read || first) qs
    pure ((if first then [.reads h e ref] else []) ++ [.either n ps qs], read || first)
  | t => do
    if !t.looksInto h then return ([t], read)
    if read && once then throw .unset
    let own : List PatternTest := match t with
      | .reads x _ _ => if x == h then [] else [t]
      | _ => [t]
    pure (if read then own else .reads h e ref :: own, true)

/-- `PatternTest.reading` for each of the tests, in order. -/
def PatternTest.allReading (h : Name) (e : Expr) (ref once read : Bool) :
    List PatternTest → Except CaseFault (List PatternTest)
  | [] => pure []
  | t :: ts => do
    let (first, read) ← t.reading h e ref once read
    pure (first ++ (← PatternTest.allReading h e ref once read ts))
end

/-- The meaning `m` of a pattern for the value of the type `t` that the pattern
reaches as `r` says, with the reading of the value. -/
def Reach.reading (prog : Program) (r : Reach) (t : Ty) (m : PatternMeaning) : PatternM PatternMeaning := do
  let .read h e new _ := r | return m
  let tests ← (PatternTest.allReading h e (!new) (new && usedOnce prog 32 t) false m.tests : Except CaseFault _)
  pure { m with tests := unshared tests }

/-- The meaning `m` of an alternative that has the elements of sequences read.
They are gone after it, so no name can stand for a new value among them, nor is one
bound to a value that is passed by value, and one
for a reference that a getter gave asks for it again. The value that `r` reads
is not among them. -/
def Reach.alternative (prog : Program) (r : Reach) (m : PatternMeaning) : Except CaseFault PatternMeaning := do
  let mut names := m.names
  for t in m.tests do
    if let .reads h e ref := t then
      let own := match r with
        | .read x .. => x == h
        | _ => false
      if !own && names.any (·.parts.any fun p => placeRoot? p.place == some h) then
        let byValue := names.any (·.parts.any fun p => p.place == .var h && p.kind == .plain && byValueIn prog p.ty)
        if byValue then throw (.pattern "alternatives that name a new value")
        let .place q := e | throw .unset
        if !ref then throw .unset
        names := names.map fun c => { c with parts := c.parts.map fun p => { p with place := placedIn h q p.place } }
  pure { m with names }

/-- The types in scope once what the tests `ts` read is read. -/
def readTypes (prog : Program) (env : TyEnv) (ts : List PatternTest) : TyEnv :=
  ts.foldl (init := env) fun env t => match t with
    | .reads h e _ => env.push h ((inferExpr prog env .unknown e).2.getD .unknown)
    | _ => env

end MojoGrimoire.Parse
