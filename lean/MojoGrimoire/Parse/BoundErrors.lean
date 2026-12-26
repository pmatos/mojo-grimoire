import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.Raised

/-!
The errors that the body of a generic function can raise by the bounds of its type
parameters, and not in an instance (#1918).

A trait's method that `raises E` gives the errors of a `try` in a generic function
the type `E`, and so its handlers theirs. The method of the type argument may raise
nothing, and the instance has the same handlers all the same. So each `try` of the
instance starts with a mark (`mayRaiseCall`) of the errors that the generic
declaration, inferred, has there; inference drops it with the `try`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The types of the errors that the body of each `try` in the statement `s`, as
inferred, can raise, in the order of the text. -/
def stmtTryErrors (prog : Program) (env : TyEnv) : Stmt → List (List Ty)
  | .ifElse c a b =>
    (if c == .call "$try" [] then
      [distinctTypes (match a with
        | [.ifElse (.call "$success" []) body _] => blockErrors prog env body
        | a => blockErrors prog env a)] else []) ++ tryErrors prog env a ++ tryErrors prog env b
  | .whileLoop _ b => tryErrors prog env b
  | _ => []

/-- The types of the errors that the body of each `try` in the statements `ss` can raise. -/
def tryErrors (prog : Program) (env : TyEnv) : List Stmt → List (List Ty)
  | [] => []
  | s :: rest =>
    let env' := match s with
      | .decl x t _ => env.push x t
      | _ => env
    stmtTryErrors prog env s ++ tryErrors prog env' rest
end

/-- The statements `body` of a `try` after a mark of the errors `ts`. -/
def markedErrors (ts : List Ty) (body : List Stmt) : List Stmt :=
  if ts.isEmpty then body else .expr (.call mayRaiseCall (ts.map typeOperand)) :: body

mutual
/-- The statement `s`, where each `try` has a mark of its errors among `marks`, and
the marks for those after it. -/
def markTry (marks : List (List Ty)) : Stmt → Stmt × List (List Ty)
  | .ifElse c a b =>
    let own := if c == .call "$try" [] then marks.head? else none
    let (a, marks) := markTries (if own.isSome then marks.drop 1 else marks) a
    let (b, marks) := markTries marks b
    let a := match own, a with
      | some ts, [.ifElse (.call "$success" []) body more] => [.ifElse (.call "$success" []) (markedErrors ts body) more]
      | some ts, a => markedErrors ts a
      | none, a => a
    (.ifElse c a b, marks)
  | .whileLoop c b =>
    let (b, marks) := markTries marks b
    (.whileLoop c b, marks)
  | s => (s, marks)

/-- The statements `ss` with such marks, and the marks left. -/
def markTries (marks : List (List Ty)) : List Stmt → List Stmt × List (List Ty)
  | [] => ([], marks)
  | s :: rest =>
    let (s, marks) := markTry marks s
    let (rest, marks) := markTries marks rest
    (s :: rest, marks)
end

/-- The instance `fd`, before inference, of a generic function that the program
`inferred` declares, with the errors that the bounds give to each `try`. An error
whose type depends on a type parameter leaves no mark: the instance raises its own. -/
def withBoundErrors (inferred : Program) (fd : FunDecl) : FunDecl :=
  match (decodeInstance fd.name).bind fun (g, _) => genericDecl inferred g with
  | none => fd
  | some generic =>
    let found := tryErrors inferred { vars := generic.params.map fun p => (p.name, p.ty), resolved := [] } generic.body
    let fixed (t : Ty) : Bool := t == errorTy inferred || match t with
      | .struct s => (findStruct inferred s).any (!·.archetype)
      | _ => false
    let marks := found.map (·.filter fixed)
    if marks.all (·.isEmpty) || found.length != tries fd.body then fd
    else { fd with body := (markTries marks fd.body).1 }
where
  /-- How many `try` statements the statements `ss` hold. -/
  tries (ss : List Stmt) : Nat := (tryErrors inferred { vars := [], resolved := [] } ss).length

end MojoGrimoire.Parse
