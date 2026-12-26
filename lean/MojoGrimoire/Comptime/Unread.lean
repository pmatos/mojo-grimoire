import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.PackUses
import MojoGrimoire.Parse.TargetNames

/-!
Values of compile-time code that nothing reads.

A value that cannot be computed is an error where something reads it. As the
argument of a parameter in brackets it is none by itself:
`P[bad()](3)` is a value like any other as long as no code that is reached
reads the parameter (`tests/sweep/comptime/README.md`).

After a `return` in the chosen branch of a `comptime if`, the values of
compile-time code are still computed, but for those that the program
discards.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The start of the name that stands for a value that cannot be computed. -/
def unreadPrefix : String := "$error of "

/-- The value `x` of the argument `e` for a parameter of the type `t`. One that
cannot be computed is a name that says so, the same for the same text. -/
def argumentValue (t : Ty) (e : Expr) (x : M Meaning) : M Meaning := do
  let st ← get
  if st.checking then return ← x
  match x.run st with
  | .ok (m, st) => set st; pure m
  | .error (.rejected r) =>
    unless r.error == .failedEvaluation do throw (.rejected r)
    let name := unreadPrefix ++ Print.exprText 0 e
    modify fun st => { st with marks := (name, r.error) :: st.marks }
    pure (.value (.call name []) t)
  | .error e => throw e

/-- Whether `m` is a value that cannot be computed. -/
def isUnread : Meaning → Bool
  | .value (.call f []) _ => f.startsWith unreadPrefix
  | _ => false

/-- The values `ms` that a type of the library takes, all of which it reads, as it
reads those of a struct that it holds. -/
def readAll (ms : List Meaning) : M Unit := do
  let st ← get
  unless st.marks.any (·.1.startsWith unreadPrefix) do return
  let lost := ms.any fun m => isUnread m || match m with
    | .type (.struct s) => ((st.structs.lookup (heldStruct s)).elim [] (·.2)).any (isUnread ·.2)
    | _ => false
  if lost then throw (.rejected ⟨st.current, .failedEvaluation⟩)

/-- The expression `e` that code which is reached holds: no value that cannot be
computed is in it, nor in the type of an element of a list. -/
def readValue (sc : Scope) (e : Expr) : M Expr := do
  readAll [.value e .unknown]
  let held? := match e with
    | .list _ (x :: _) | .call "Optional" [x] => some x
    | _ => none
  if let some x := held? then
    if (← get).marks.any (·.1.startsWith unreadPrefix) then
      if let some t ← typeOf sc x then readAll [.type t]
  pure e

/-- The values of compile-time code in the expressions `es`, each with whether it is
an argument in brackets: what `comptime (e)` asks for, the names of variables,
which may be constants, and the arguments of functions. One that names a copy
of a function is left out, as the copy is not reached. -/
def valuesIn (es : List Expr) : List (Bool × Expr) :=
  let given (bs : List BracketArg) : List (Bool × Expr) :=
    (bs.filter fun (_, e) => (Expr.callNames e).all fun f => (nameParts f).isNone).map fun (_, e) => (true, e)
  let note (e : Expr) : Option (StateM (List (Bool × Expr)) Expr) := match e with
    | .call f [_] => if f == ctValueCall then some (modifyGet fun out => (e, out ++ [(false, e)])) else none
    | .place (.var _) => some (modifyGet fun out => (e, out ++ [(false, e)]))
    | _ => none
  let brackets (e : Expr) : Option (StateM (List (Bool × Expr)) Expr) := match e with
    | .callValue _ (.place (.index (.var _) i)) _ => some (modifyGet fun out => (e, out ++ given (indexArgs i)))
    | .call f _ => (nameParts f).bind fun
      | (_, [.brackets bs]) => some (modifyGet fun out => (e, out ++ given bs))
      | _ => none
    | _ => none
  ((Expr.listVisit note es).run []).2 ++ ((Expr.listVisit brackets es).run []).2

/-- The expressions of the statement `s` whose values are computed after the
end of a path. A value that it discards is none, nor is the `Int` of one. -/
def lateValues : Stmt → List Expr
  | .print es => es
  | .discard (.call f [e]) => if f == ctValueCall || f == "Int" && e matches .call "$ct" _ then [] else [.call f [e]]
  | .discard e => [e]
  | .decl _ _ (some e) | .refDecl _ e | .assign _ e | .expr e | .ret (some e) | .ifElse e _ _ | .whileLoop e _ => [e]
  | _ => []

end MojoGrimoire.Comptime
