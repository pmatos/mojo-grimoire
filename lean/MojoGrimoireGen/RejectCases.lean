import MojoGrimoireGen.Mutations
import MojoGrimoire.Parse.CaseErrors

/-!
Rejected programs with patterns and types with cases (#1810), beside those of
`MojoGrimoireGen.Reject`: `invalidPattern`, `caseWithoutType` and
`guardFallsThrough` by a `match` of an `Int` against a tuple, a case of no type
and a `guard` whose block ends, at the end of `main`, and `invalidCase` by an
`enum` with a case that has parentheses.
-/

namespace MojoGrimoireGen.Reject

open MojoGrimoire MojoGrimoire.Core MojoGrimoire.Parse

/-- The patterns and the types with cases that make a program rejected with
each class. -/
def cases : List (String × (Program → Program)) := [
  ("invalidPattern", fun p =>
    let any : Expr := .call "$any" []
    atEnd p [.ifElse (.call "$match" [.int 1]) [.ifElse (.call "$of" [.call "$tuple" [any, any]]) [.pass] []] []]),
  ("caseWithoutType", fun p =>
    atEnd p [.decl "m0" .unknown (some (.call (caseOfExpected false) [.str "m1"]))]),
  ("guardFallsThrough", fun p =>
    atEnd p [.decl "m0" .bool (some (.bool true)), .ifElse (.call "$guard" [.place (.var "m0")]) [] [.pass]]),
  ("invalidCase", fun p =>
    let maker : FunDecl := { name := "m1", params := [], result := .struct "M0", body := makerBody 0 [] }
    { addStruct p { plainStruct "M0" [] with fieldwiseInit := false, methods := [maker], statics := ["m1"] } with
      cases := [{ name := "M0", union := false, cases := [("m1", true)] }] })]

/-- Every mutation, with the class of the rejection it makes. -/
def allMutations : List (String × (Program → Program)) := mutations ++ cases

/-- The rejection of the program `prog` as parsed: that of its types with
cases, or that of the program that they stand for (`rejection?`). -/
def rejectionWithCases? (prog : Program) : Option Check.Rejection :=
  match withCases prog with
  | .ok p => rejection? p
  | .error r => some r

end MojoGrimoireGen.Reject
