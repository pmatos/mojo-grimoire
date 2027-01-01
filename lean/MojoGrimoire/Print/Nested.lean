import MojoGrimoire.Print.Type
import MojoGrimoire.Core.Closure
import MojoGrimoire.Core.Slice

/-!
The text of the parts of a head that a `def` in a block and a `lambda` share
(#937): parameters, capture lists and results; and the text of slices.
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core

/-- The text of the parameter `x` of a function inside a function, whose
convention has the number `c`, with its type and its default value. -/
def headParamText (c : Int) (x : Name) (type : String) (default : Option String) : String :=
  paramConvText ((convOrder[c.toNat]?).getD .read) x ++ x ++ (if type.isEmpty then "" else ": " ++ type) ++
    (default.map (" = " ++ ·)).getD ""

/-- The text of a parameter in brackets of the kind `kind`: its name `x`, which one of a function type may
lack, its bounds or its type, and its default value. -/
def bracketParamText (kind : CtKind) (x : Name) (bounds : List Name) (t : Ty) (default : Option String) : String :=
  let bound := if !bounds.isEmpty then " & ".intercalate bounds else if t == .unknown then "" else tyText t
  (if kind == .variadic then "*" else "") ++ x ++ (if x == "" || bound == "" then "" else ": ") ++ bound ++
    (default.map (" = " ++ ·)).getD ""

/-- The texts of parameters in brackets, each with its kind, after one of the kind `last`, with the
marks `//`, after those that take no argument in brackets, `/`, after those
that take theirs only by position, and `*`, before
those that take theirs by name. -/
def markedKinds (last : CtKind) : List (CtKind × String) → List String
  | [] => if last == .inferred then ["//"] else if last == .positional then ["/"] else []
  | (k, text) :: ps =>
    (if last == .inferred && k != .inferred then ["//"] else []) ++
    (if last == .positional && k != .positional then ["/"] else []) ++
    (if k == .keyword && last != .keyword && last != .variadic then ["*"] else []) ++
    text :: markedKinds k ps

/-- The parameters in brackets `ps` of a `lambda`, which have the texts `texts`, with the brackets. -/
def headBrackets (ps : List Expr) (texts : List String) : String :=
  let kind : Expr → CtKind
    | .call _ (.int k :: _) => (kindOrder[k.toNat]?).getD .either
    | _ => .either
  if ps.isEmpty then "" else "[" ++ ", ".intercalate (markedKinds .either ((ps.map kind).zip texts)) ++ "]"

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

/-- The text between the brackets of a slice whose parts are `ps` and
whose written ones have the texts `args`. -/
def partTexts : List SlicePart → List String → List String
  | [], _ => []
  | .absent :: ps, args => "" :: partTexts ps args
  | _ :: ps, a :: args => a :: partTexts ps args
  | _ :: ps, [] => "" :: partTexts ps []

/-- The text of a slice that stands beside other indices, whose parts have the texts
`ps`, `None` for one that is not written (#2047). -/
def sliceText (ps : List String) : String :=
  let shown := ps.map fun p => if p == "None" then "" else p
  ":".intercalate (if shown.getLast? == some "" then shown.dropLast else shown)

/-- What stands in the brackets after a type of the library that has fewer arguments there than
parameters (`MojoGrimoire.Parse.countedTerm`). -/
def shortNames : List (Name × String) := [("Array", "Int"), ("Dict", "Int"), ("DictEntry", "Int"), ("Tuple", "")]

end MojoGrimoire.Print
