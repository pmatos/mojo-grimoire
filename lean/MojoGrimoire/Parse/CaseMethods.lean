import MojoGrimoire.Check.Env
import MojoGrimoire.Check.Printable
import MojoGrimoire.Parse.CaseTypes

/-!
How the values of an `enum` or a `union` are compared and written (#1810).

An `enum` always has `==`, and a `union` when it declares `Equatable`: two
values are equal when they have one case, and what it holds is equal. A type
that says it is `Equatable` but holds a value that is not has no `==`, which only
a use of that finds out. A type with parameters has these methods for each set of
its arguments, so whether what it holds can be compared is known.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The statements that write a value of the type with cases `t`, whose struct is
`sd`: the type, the case, and for a `union` what it holds in parentheses
(#1810). In place of a value that cannot be written stands what shows that
(`lacking`). -/
def caseWriter (prog : Program) (t : CaseType) (sd : StructDecl) : List Stmt :=
  let text (c : Name) : List Stmt :=
    let parts := (sd.fields.filter (isFieldOfCase c ·.1)).mapIdx fun i (f, u) =>
      writeParts (if i == 0 then [] else [.str ", "]) ++
        if printable prog u then writeParts [.place (heldAt (.var "self") f)] else [.expr (.call (lacking "Writable") [])]
    writeParts [.str (prog.shownName sd.name ++ "." ++ c ++ if t.union then "(" else "")] ++ parts.flatten ++
      if t.union then writeParts [.str ")"] else []
  t.cases.mapIdx (fun k (c, _) => .ifElse (hasCase (.var "self") k) (text c) []) ++ [.pass]

/-- The method that compares two values of the type with cases `t`, whose
struct is `sd`. -/
def caseEquality (t : CaseType) (sd : StructDecl) : FunDecl :=
  let compare (k : Nat) (c : Name) : Option Stmt :=
    let same := (sd.fields.filter (isFieldOfCase c ·.1)).map fun (f, _) =>
      Expr.binary .eq (.place (heldAt (.var "self") f)) (.place (heldAt (.var "other") f))
    match same with
    | [] => none
    | e :: es => some (.ifElse (hasCase (.var "self") k) [.ret (some (es.foldl (.binary .and) e))] [])
  let tag (x : Name) : Expr := .place (.field (.var x) tagField)
  ⟨"__eq__", [⟨.read, "self", .struct sd.name⟩, ⟨.read, "other", .struct sd.name⟩], .bool,
    .ifElse (.binary .ne (tag "self") (tag "other")) [.ret (some (.bool false))] [] ::
      (t.cases.mapIdx fun k (c, _) => compare k c).filterMap id ++ [.ret (some (.bool true))], none, false⟩

/-- The opposite of `caseEquality`. -/
def caseInequality (s : Name) : FunDecl :=
  ⟨"__ne__", [⟨.read, "self", .struct s⟩, ⟨.read, "other", .struct s⟩], .bool,
    [.ret (some (.unary .not (.binary .eq (.place (.var "self")) (.place (.var "other")))))], none, false⟩

/-- The struct `sd` with the methods that compare its values, when it is that of
a type with cases that has them and declares none. -/
def withCaseEquality (prog : Program) (sd : StructDecl) : StructDecl :=
  match prog.cases.find? (·.name == sd.name) with
  | none => sd
  | some t =>
    let declares (m : Name) : Bool := sd.methods.any (·.name == m)
    let compared := sd.fields.all fun
      | (_, .list (.struct s)) => !prog.structs.any (·.name == s) || equatable prog (.struct s)
      | _ => true
    if t.union && !sd.conformances.contains "Equatable" || declares "__eq__" || !compared then sd else
    let made := caseEquality t sd :: if declares "__ne__" then [] else [caseInequality sd.name]
    { sd with methods := sd.methods ++ made }

end MojoGrimoire.Parse
