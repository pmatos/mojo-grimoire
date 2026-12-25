import MojoGrimoire.Comptime.Expression
import MojoGrimoire.Comptime.Captures

/-!
The clauses of a comprehension, whose names stand for no value of
compile time, and the elements that they make.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the expression `e` is a literal of a number or a text, or made of such
literals, also under the names of constants that are declared without a type. -/
def writesLiteral (sc : Scope) : Nat → Expr → M Bool
  | 0, _ => pure false
  | n + 1, e => match e with
    | .int _ | .num _ | .str _ => pure true
    | .unary _ a => writesLiteral sc n a
    | .binary _ a b => do pure ((← writesLiteral sc n a) && (← writesLiteral sc n b))
    | .place p => do
      let structs := (← get).structs
      let m ← match p with
        | .var x => match sc.names.lookup x with
          | some m => pure (some m)
          | none => constantOf none "" [] x
        | .field (.var s) x =>
          let owner := match sc.names.lookup s with
            | some (.type (.struct y)) => ((structs.lookup y).map (·.1)).getD y
            | _ => s
          constantOf (some owner) "" [] x
        | _ => pure none
      match m with
      | some (.later _ .unknown e names ..) => writesLiteral { sc with names } n e
      | _ => pure false
    | _ => pure false

/-- Reads `e`, which a comprehension adds to a set or makes a key of. An
integer that a constant with a type gives is an `Int`, and no literal. -/
def readKey (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  let read ← r.expr sc e
  if !integral read || (← writesLiteral sc 100 e) then return read
  return .call "Int" [read]
where
  /-- Whether `e` is an operation on integers, or one of them. -/
  integral : Expr → Bool
    | .int _ => true
    | .unary _ a => integral a
    | .binary op a b => op.intOp?.isSome && integral a && integral b
    | _ => false

/-- Reads what follows the clauses `for` of a comprehension: its tests, and the
element, or the key and the value. It calls the method that takes them
(`MojoGrimoire.Core.compMethod`), of whatever type is expected. -/
def readEnd (r : Reader) (sc : Scope) : Expr → M Expr
  | .call "$when" [c, e] => do pure (.call "$when" [← r.expr sc c, ← readEnd r sc e])
  | e => do
    callMethod r none (compMethod e)
    match e with
    | .call "$member" [a] => pure (.call "$member" [← readKey r sc a])
    | .call "$pair" [k, v] => pure (.call "$pair" [← readKey r sc k, ← r.expr sc v])
    | e => r.expr sc e

/-- Reads the clause `for` of a comprehension that binds `bound` to each element
of `source`: what follows, `rest`, stands in the loop that the clause is. No
comprehension runs at compile time. -/
def clauseStep (r : Reader) (sc : Scope) (f : Name) (bound source rest : Expr) : M Expr := do
  if sc.static then outside "a comprehension in compile-time code"
  let source ← r.expr sc source
  let (x, parts) := loopTarget ((loopBinding? f).getD .plain) bound
  let names := clauseNames f bound
  let inner := { sc with
    wrap := fun ss => sc.wrap [.whileLoop (.call f [source]) (.decl x .unknown none :: parts ++ ss)]
    names := names.map (·, .dynamic) ++ sc.names }
  let before := (← get).kept
  modify fun st => { st with kept := [] }
  let rest ← readEnd r inner rest
  -- A variable of the clause ends with its loop.
  modify fun st => { st with kept := before ++ st.kept.filter fun (_, p) => !names.contains (rootOf p) }
  pure (.call f [bound, source, rest])

end MojoGrimoire.Comptime
