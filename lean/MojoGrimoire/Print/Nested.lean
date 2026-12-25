import MojoGrimoire.Print.Type
import MojoGrimoire.Core.Closure

/-!
The text of the parts of a head that a `def` in a block and a `lambda` share
(#937): parameters, capture lists and results.
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core

/-- The text of the parameter `x` of a function inside a function, whose
convention has the number `c`, with its type and its default value. -/
def headParamText (c : Int) (x : Name) (type : String) (default : Option String) : String :=
  paramConvText ((convOrder[c.toNat]?).getD .read) x ++ x ++ (if type.isEmpty then "" else ": " ++ type) ++
    (default.map (" = " ++ ·)).getD ""

/-- The texts of parameters, separated by commas, with the markers `/` after
the first `slash` and `*` after the first `star`. -/
def markedText (slash star : Expr) (ps : List String) : String :=
  let after (m : Expr) (s : String) (ps : List (Nat × String)) : List (Nat × String) := match m with
    | .int k => if k < 0 then ps else ps.filter (fun p => (p.1 : Int) < k) ++ [(k.toNat, s)] ++ ps.filter (fun p => (p.1 : Int) ≥ k)
    | _ => ps
  let numbered := ps.zipIdx.map fun (p, i) => (i, p)
  ", ".intercalate ((after slash "/" (after star "*" numbered)).map (·.2))

/-- The text of the entry of a capture list, whose target has the text `s`. -/
def captureText (m : Name) (s : String) : String :=
  let (m, up) := if m.endsWith "^" then ((m.dropEnd 1).toString, "^") else (m, "")
  if s.isEmpty then m ++ up else m ++ " " ++ s ++ up

/-- The text of a capture list, if the function is a closure. Each entry has
the text of a call of its word. -/
def capturesText (closed : Bool) (cs : List (Expr × String)) : String :=
  let entry : Expr × String → String
    | (.call m _, s) => captureText m ((s.drop (m.length + 1)).dropEnd 1).toString
    | (_, s) => s
  if closed then " {" ++ ", ".intercalate (cs.map entry) ++ "}" else ""

/-- The text of a result of the type `t`, which is a reference into `os` when
`byRef` holds. -/
def headResultText (os : List Expr) (byRef : Bool) (t : String) : String :=
  " -> " ++ (if byRef then "ref [" ++ ", ".intercalate (os.filterMap fun e => ((Expr.text? e).bind heldPart?).map originPartText) ++ "] " else "") ++ t

end MojoGrimoire.Print
