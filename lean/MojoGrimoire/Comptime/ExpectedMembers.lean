import MojoGrimoire.Comptime.Evaluate
import MojoGrimoire.Comptime.Decided
import MojoGrimoire.Comptime.Closures

/-!
A pattern that is written `.c`, with no type before it, and braces with names, as in
`{x=1, y=2}` (#1810).

It takes the type from the part of the subject that it stands for. A case of an
`enum` is found by inference (`MojoGrimoire.Parse.patternMeaning`). Any other
member of a type is what compile-time code gives, so `.c` stands for `T.c`
there, once inference has told the type `T`
(`tests/sweep/match-patterns/README.md`). In an expression the values of `.c`
are kept for inference instead (`MojoGrimoire.Comptime.keepExpected`). Braces with a
name before one of the values that they hold are a call of the expected type with
these arguments (`tests/sweep/named-braces/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether `.c` may be a member that is no case of an `enum` and no value of
the library's `DType`. -/
def mayBeMember (c : Name) : M Bool := do
  if ← isMemberName c then return true
  let cases := (← get).source.cases
  pure (!cases.any (·.cases.any (·.1 == c)) && (NumTy.ofDType? c).isNone)

/-- Whether the expression is braces that may be a call of the type which is expected of them. -/
def isBraces : Expr → Bool
  | .call f args => f == namedBraces || f == setCall || f == dictCall && args.isEmpty
  | _ => false

mutual
/-- Whether the expression `e`, which starts with `.c`, says more than the names of members and
their arguments in order (#1819): it has named arguments, or arguments in brackets before those of
a call, or calls a method that a type has by itself, such as `.__init__(3)` or `.MAX.__sub__(1)`. -/
def spelledOut : Expr → Bool
  | .call f (.str c :: args) => f == caseOfExpected true && spelledCall c args
  | .method p m args => spelledCall m args || placeSpelledOut p
  | .callValue .. => true
  | .place p | .transfer p | .copy p => placeSpelledOut p
  | _ => false

/-- `spelledOut` for a place. -/
def placeSpelledOut : Place → Bool
  | .deref _ e => spelledOut e
  | .field p _ | .index p _ | .transferred p => placeSpelledOut p
  | .var _ => false

/-- Whether the call of the method `m` with `args` has a named argument or is one of a type itself,
or an argument holds another member of the type expected there. -/
def spelledCall (m : Name) (args : List Expr) : Bool :=
  m.startsWith "__" || m == "copy" || args.any fun a =>
    (splitKeyword a).1.isSome || [true, false].any fun called => Expr.names (caseOfExpected called) a
end

/-- Whether the expression is one whose type this pass finds from where it stands: a
member that is written `.c` as a pattern, what starts with one in a value, or braces, `{x=e}` or `{e}`. -/
def takesType (e : Expr) : Bool :=
  startsExpected e || match e with
  | .call "$case" [.list .unknown [], .str _] => true
  | e@(.call ..) => isBraces e
  | _ => false

/-- The expression `e`, which `takesType`, with the number `i`: inference tells the
type that is expected of it. -/
def askedAs (i : Nat) (e : Expr) : Expr :=
  if startsExpected e then .call askedOfStart [.int i] else match e with
  | .call f args => .call (if isBraces e then askedBraces else f) (args ++ [.int i])
  | e => e

/-- The expression `e` with the braces in it that have a number (`askedAs`) as they were written: those that hold the
arguments in brackets of a call have the type of a parameter there, and need no question. -/
def unasked (e : Expr) : Expr :=
  let written : Expr → Option (Id Expr)
    | .call f args => if f != askedBraces then none else
      let args := args.dropLast
      some <| .call (if args.isEmpty then dictCall else if args.any fun e => (splitKeyword e).1.isSome then namedBraces else setCall) args
    | _ => none
  match Id.run (Stmt.visit written (.expr e)) with
  | .expr e => e
  | _ => e

/-- What the expression, which `takesType`, stands for where a type with the name `x`
is expected: the member `x.c`, or what starts with it, or the call `x(…)`. -/
def withType (x : Name) (e : Expr) : Expr :=
  if startsExpected e then startedBy x e else match e with
  | .call "$case" [_, .str c] => .call "$member" [.place (.field (.var x) c)]
  | .call _ args => .call x args
  | e => e

/-- Whether a struct of the program has a method `c` that a value of `.c` or a call
`.c(…)` needs the type for: any where nothing calls it and it is no constant and no case, and
one with parameters in brackets where something does. -/
def namesMethod (c : Name) (called : Bool) : M Bool := do
  let source := (← get).source
  let owners := source.structs.filter fun sd => !sd.trait && sd.methods.any (·.name == c)
  pure (if called then owners.any fun sd => ((signature? source (signatureKey (some sd.name) c 0)).getD {}) != {}
    else !owners.isEmpty && !source.constants.any (declaresName ·.name c) && !source.cases.any (·.cases.any (·.1 == c)))

/-- Whether compile-time code may have to find the type of the expression, which
`takesType`. -/
def needsType (e : Expr) : M Bool := do
  if startsExpected e then
    return spelledOut e || (← (startName? e).elim (pure false) fun (c, called) => namesMethod c called)
  match e with
  | .call _ args => if isBraces e then pure true else (args.getLast?.bind text?).elim (pure false) mayBeMember
  | _ => pure false
where
  /-- The text of a literal. -/
  text? : Expr → Option String
    | .str c => some c
    | _ => none

/-- The statement `s` with a number for each expression of its own that
`takesType`, and these expressions as written. Braces under a `^` keep
their form, which is an error for any type (`MojoGrimoire.Parse.TyEnv.placeless`). -/
def numberMembers (s : Stmt) : Stmt × List Expr :=
  (Stmt.visit (m := StateM (List Expr)) (fun e =>
    let given := match e with | .transfer (.deref _ b) => isBraces b | _ => false
    if given then some (pure e) else if !takesType e then none else some do
      let seen ← get
      set (seen ++ [e])
      pure (askedAs seen.length e)) s).run []

/-- `withType` in a statement: what braces stand for where they are a part of an expression, as an argument is, is
marked (`bracedCall`). -/
def withTypeInside (x : Name) (e : Expr) : Expr :=
  if isBraces e then .call bracedCall [withType x e] else withType x e

/-- The value `e` of a statement with no mark on the braces that it is, or that an element of its literal is: these are
made in turn, and fit an initializer or none (#2507). -/
def elementsUnbraced : Expr → Expr
  | .call "$braced" [e] => e
  | .list t es => .list t (es.attach.map fun ⟨e, _⟩ => elementsUnbraced e)
  | e@(.call f es) => if f == tupleCall then .call f (es.attach.map fun ⟨e, _⟩ => elementsUnbraced e) else e
  | e => e

/-- The statement `s` with no mark on the braces that are its whole value, or that it raises. -/
def wholeUnbraced : Stmt → Stmt
  | .decl x t e => .decl x t (e.map elementsUnbraced)
  | .assign p e => .assign p (elementsUnbraced e)
  | .ret e => .ret (e.map elementsUnbraced)
  | .discard e => .discard (unbraced e)
  | .expr (.call "$raise" args) => .expr (.call raiseCallee (args.map unbraced))
  | .expr e => .expr (unbraced e)
  | s => s

/-- The conditional `e` with no mark on the braces that are an arm: an arm is a value of its own, as that of a
statement is. -/
def armsUnbraced : Expr → Expr
  | .call "$braced" [e] => e
  | .call "$if" [c, a, b] => .call condCall [c, armsUnbraced a, armsUnbraced b]
  | e => e

/-- The statement `s`, in which the expression with the number `i` stands for what it
is with the type named `known i` (`withType`), if that is known, and else as
it was written (`members`), with the mark where only the traits of the type are known (`open_ i`). -/
def putMembers (members : List Expr) (known : Nat → Option Name) (open_ : Nat → Bool) (s : Stmt) : Stmt :=
  let s := wholeUnbraced <| Id.run (Stmt.visit (fun
    | e@(.call _ args) => do
      let .int i ← args.getLast? | none
      let written ← members[i.toNat]?
      guard (askedAs i.toNat written == e)
      let kept := if open_ i.toNat && isBraces written then .call bracedCall [written] else written
      some (((known i.toNat).map (withTypeInside · written)).getD kept)
    | _ => none) s)
  Id.run (Stmt.visit (fun e => if e matches .call "$if" _ then some (pure (armsUnbraced e)) else none) s)

mutual
/-- The types that inference tells of the numbered members in the statement. -/
def membersAsked : Stmt → List (Nat × Ty)
  | .ifElse c a b => ownMembers (.expr c) ++ membersAskedIn a ++ membersAskedIn b
  | .whileLoop c body => ownMembers (.expr c) ++ membersAskedIn body
  | s => ownMembers s
where
  /-- Those in the expressions of the statement itself. -/
  ownMembers (s : Stmt) : List (Nat × Ty) :=
    ((Stmt.visit (m := StateM (List (Nat × Ty))) (fun
      | .call f [.int i, .list t []] => if f != memberQuestion then none else some do
        modify ((i.toNat, t) :: ·)
        pure (.bool true)
      | _ => none) s).run []).2

/-- `membersAsked` for each of the statements. -/
def membersAskedIn : List Stmt → List (Nat × Ty)
  | [] => []
  | s :: ss => membersAsked s ++ membersAskedIn ss
end

/-- The statement `s` without what is in its blocks. -/
def headAlone : Stmt → Stmt
  | .ifElse c a b => .ifElse (numberOf c).2 (if a.isEmpty then [] else [.pass]) (if b.isEmpty then [] else [.pass])
  | .whileLoop c (d@(.decl _ _ none) :: _) => .whileLoop (numberOf c).2 [d, .pass]
  | .whileLoop c _ => .whileLoop (numberOf c).2 [.pass]
  | s => s

/-- Whether the statement is compile-time code, or declares a function. -/
def isCompileTime : Stmt → Bool
  | .decl x .. => (constName? x).isSome
  | .expr (.call f _) => f.startsWith "$ct" || f == fitsCall
  | .ifElse c .. | .whileLoop c _ => match (numberOf c).2 with
    | .call f _ => f.startsWith "$ct" || f == "$def"
    | _ => false
  | _ => false

/-- The type `t` that inference told, as what a name stands for. A struct that the
state has not met yet is found by its name. -/
def toldType (r : Reader) (sc : Scope) (t : Ty) : M Meaning := do
  let .struct x := t | return .type t
  if ((← get).structs.lookup (heldStruct x)).isSome || (← sourceStruct? (bareName x)).isNone then return .type t
  r.meaning { sc with names := [] } .unknown (.place (.var x))

/-- Whether the expression `e`, which `takesType`, stands for something of the type `t` that is expected (`withType`):
braces with no names do only for a struct that the program declares and for an `Optional`. -/
def madeByType (e : Expr) (t : Ty) : M Bool := do
  if !isBraces e || e matches .call "$braces" _ then return true
  if isOptionalTy t then return true
  let .struct x := t | return false
  let declared := (((← get).structs.lookup (heldStruct x)).map (·.1)).getD (bareName x)
  pure ((← sourceStruct? declared).any fun sd => !sd.trait && !isLibraryName x)

/-- The statement `asked` with its numbered members as `T.c`, for the types that
inference told in the function `fd`, and the scope `sc` with a name for each type. -/
def toldMembers (r : Reader) (sc : Scope) (fd : FunDecl) (members : List Expr) (asked : Stmt) :
    M (Scope × Stmt) := do
  let asks := membersAskedIn fd.body
  let out := (← get).out
  let open_ (i : Nat) := asks.any fun (k, t) => k == i && (match t with | .struct x => isArchetype out x | _ => false)
  let told ← asks.filterM fun (i, t) => (members[i]?).elim (pure false) (madeByType · t)
  let known ← told.mapM fun (i, t) => do pure (i, ← freshName "expected", ← toldType r sc t)
  pure ({ sc with names := known.map (fun (_, x, t) => (x, t)) ++ sc.names },
    putMembers members (fun i => (known.lookup i).map (·.1)) open_ asked)

/-- Whether one of the types that inference `told` is a struct with parameters that the state `before` has not met, such
as the one whose parameters the braces themselves give (#1917): only the present state knows what it stands for. -/
def tellsNew (before : State) (told : List (Nat × Ty)) : M Bool := do
  let now := (← get).structs
  pure <| told.any fun (_, t) => match t with
    | .struct x => (before.structs.lookup (heldStruct x)).isNone && (now.lookup (heldStruct x)).isSome
    | _ => false

/-- The statement `s`, where braces that a variable of a type with open
parameters starts with are a call of that type: `var b: Box = {v=1}`. A member of the type
that a reference names is written out too, `ref x: S = S.c` (#1819). -/
def openBraces (r : Reader) (sc : Scope) (s : Stmt) : M Stmt := do
  if let .refDecl x (.call f [.list t@(.struct T) [], e]) := s then
    if f == typedRefCall && startsExpected e && (sc.names.lookup T).isNone then
      return .refDecl x (.call f [.list t [], startedBy T e])
  let .decl x t@(.struct f) (some e@(.call _ args)) := s | return s
  if isBraces e && (← r.known sc (.var f)) matches some (.family ..) then pure (.decl x t (some (.call f args))) else pure s

/-- Whether the expression, which `takesType`, may hold another one. -/
def nests (e : Expr) : Bool := startsExpected e || isBraces e

/-- How deep braces with names nest at most. -/
def bracesDepth : Nat := 100

/-- Reads the statement `s` with `read`, where a member `.c` in its own
expressions that is no case is `T.c` for a name of the type `T` that is expected
of it, and braces are a call of that name: the types are those that
inference tells of what `read` gives. What braces hold has its types once
theirs are known. -/
def withMembers (r : Reader) (read : Scope → Stmt → M Read) (sc : Scope) (s : Stmt) (depth : Nat := bracesDepth) : M Read := do
  let depth + 1 := depth | read sc s
  let s ← openBraces r sc s
  let (asked, members) := numberMembers s
  if members.isEmpty || isCompileTime s then return ← read sc s
  unless ← members.anyM needsType do return ← read sc s
  let before ← get
  let out := (← read sc (headAlone asked)).out
  let fd ← inferWhere (← get).out { sc.within with name := askedVariable, origin := none, body := sc.wrap out }
  unless ← tellsNew before (membersAskedIn fd.body) do set before
  let (told, s) ← toldMembers r sc fd members asked
  if members.any nests && told.names.length > sc.names.length then
    withMembers r read told s depth
  else read told s

/-- The constant `e`, of which the type `t` is expected, in which a member `.c`
that is no case is `T.c`, and braces with names are a call of `T`, as in
`withMembers`, and the scope that has the names of the types. -/
def constantMembers (r : Reader) (sc : Scope) (t : Ty) (e : Expr) (depth : Nat := bracesDepth) : M (Scope × Expr) := do
  let depth + 1 := depth | return (sc, e)
  let e := unasked e
  let (.expr q, members) := numberMembers (.expr e) | return (sc, e)
  if members.isEmpty then return (sc, e)
  unless ← members.anyM needsType do return (sc, e)
  let before ← get
  let asked ← r.expr sc q
  let fd ← inferWhere (← get).out
    { sc.within with name := askedVariable, origin := none, body := [.decl askedVariable t (some asked)] }
  set before
  let (told, .expr e) ← toldMembers r sc fd members (.expr q) | return (sc, e)
  if members.any nests && told.names.length > sc.names.length then constantMembers r told t e depth
  else return (told, e)

/-- The pattern `p` of compile-time code in which a member `.c` that is no case is
`T.c`, as in `withMembers`, and the scope that has the names of the types.
`matching` gives the statement that matches the constant with a pattern. -/
def patternMembers (r : Reader) (sc : Scope) (matching : Expr → Stmt) (p : Expr) : M (Scope × Expr) := do
  let (.expr q, members) := numberMembers (.expr p) | return (sc, p)
  if !(← members.anyM needsType) then return (sc, p)
  let fd ← inferWhere (← get).out { sc.within with name := askedVariable, origin := none, body := [matching q] }
  let (sc, .expr p) ← toldMembers r sc fd members (.expr q) | return (sc, p)
  return (sc, p)

end MojoGrimoire.Comptime
