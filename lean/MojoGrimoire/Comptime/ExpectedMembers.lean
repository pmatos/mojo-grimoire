import MojoGrimoire.Comptime.Evaluate
import MojoGrimoire.Comptime.Decided
import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.Closures

/-!
A member that is written `.c`, with no type before it (#1810).

It takes the type from the one that is expected where it stands. A case of an
`enum` is found by inference (`MojoGrimoire.Parse.expectedCase`). Any other
member of a type is what compile-time code gives, so `.c` stands for `T.c`
there, once inference has told the type `T`
(`tests/sweep/match-patterns/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether `.c` may be a member that is no case of an `enum` and no value of
the library's `DType`. -/
def mayBeMember (c : Name) : M Bool := do
  if ← isMemberName c then return true
  let cases := (← get).source.cases
  pure (!cases.any (·.cases.any (·.1 == c)) && (NumTy.ofDType? c).isNone)

/-- The callee, the argument before the name, and the name of a member that is
written `.c`: in an expression, or as a pattern. -/
def writtenMember? : Expr → Option (Name × List Expr × Name)
  | .call "$case" [.list .unknown [], .str c] => some ("$case", [.list .unknown []], c)
  | .call f [.str c] => if f == caseOfExpected false then some (f, [], c) else none
  | _ => none

/-- The statement `s` with a number for each member `.c` in its own expressions,
and these members as written. -/
def numberMembers (s : Stmt) : Stmt × List (Name × List Expr × Name) :=
  (Stmt.visit (m := StateM (List (Name × List Expr × Name))) (fun e =>
    (writtenMember? e).map fun (f, before, c) => do
      let seen ← get
      set (seen ++ [(f, before, c)])
      pure (.call f (before ++ [.str c, .int seen.length]))) s).run []

/-- The statement `s`, in which the member with the number `i` stands for
`T.c` of the type with the name `known i`, if that is known, and else as it was
written (`members`). -/
def putMembers (members : List (Name × List Expr × Name)) (known : Nat → Option Name) (s : Stmt) : Stmt :=
  Id.run (Stmt.visit (fun
    | .call f args => do
      let .int i ← args.getLast? | none
      let (g, before, c) ← members[i.toNat]?
      guard (f == g && args == before ++ [.str c, .int i])
      let member (x : Name) : Expr :=
        let e : Expr := .place (.field (.var x) c)
        if f == "$case" then .call "$member" [e] else e
      some (((known i.toNat).map member).getD (.call f (before ++ [.str c])))
    | _ => none) s)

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

/-- Reads the statement `s` with `read`, where a member `.c` in its own
expressions that is no case is `T.c` for a name of the type `T` that is expected
of it: the types are those that inference tells of what `read` gives. -/
def withMembers (read : Scope → Stmt → M Read) (sc : Scope) (s : Stmt) : M Read := do
  let (asked, members) := numberMembers s
  if members.isEmpty || isCompileTime s then return ← read sc s
  unless ← members.anyM (mayBeMember ·.2.2) do return ← read sc s
  let before ← get
  let out := (← read sc (headAlone asked)).out
  let fd ← inferWhere (← get).out { sc.within with name := askedVariable, origin := none, body := sc.wrap out }
  set before
  let known ← (membersAskedIn fd.body).mapM fun (i, t) => do pure (i, ← freshName "expected", t)
  read { sc with names := known.map (fun (_, x, t) => (x, .type t)) ++ sc.names }
    (putMembers members (fun i => (known.lookup i).map (·.1)) asked)

end MojoGrimoire.Comptime
