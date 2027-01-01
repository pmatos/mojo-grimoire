import MojoGrimoire.Core.TextLayout
import MojoGrimoire.Core.TextTemplate
import MojoGrimoire.Parse.TextFunctions

/-!
What a t-string writes (#1820): the texts and the values of its holes, one
after the other. `print`, `String` and what else writes values take these parts
as arguments of their own, so each is read when it is written.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A part of what a call writes, and whether it is in a hole of a t-string. -/
abbrev WrittenPart := Expr × Bool

/-- The parts that the bound argument `e` writes, if it is a t-string or a
variable that holds one, which writes itself and then no text: so it counts as a t-string, which
`String` writes once. -/
def TyEnv.templateArg (env : TyEnv) (e : Expr) : Option (List WrittenPart) :=
  let held (m : Name) := do
    let some (.struct s) := env.lookup m | none
    guard (isTemplateTy (.struct s))
    return [(.place (.var m), false), (.str "", false)]
  match e with
  | .call f [.call _ args] =>
    if !isTemplateName f then none else
    let (l, parts) := splitLayout args
    some (parts.zipIdx.map fun (p, i) => (p, l.any (·.holes.contains i)))
  | .place (.var m) | .transfer (.var m) => held m
  | _ => none

/-- The parts of a t-string with the texts and holes `args` (`templateCall`), whose
own calls are bound. The text before, between and after the holes is a part where it is empty too, which a writer of
the program sees. A hole borrows what it names, also when a `^` marks
it. -/
def TyEnv.templateParts (env : TyEnv) (args : List Expr) : List WrittenPart :=
  let parts := args.zipIdx.flatMap fun (e, i) =>
    if i % 2 == 0 then [(e, false)]
    else if e matches .place _ | .transfer _ then [(borrowedTransfer e, true)]
    else (env.templateArg e).getD [(e, true)]
  if parts.isEmpty then [(.str "", false)] else parts

/-- The arguments of a call that writes `values`, with those that are
t-strings as their parts, which the layout `l` then joins. -/
def TyEnv.writtenArgs (env : TyEnv) (l : TextLayout) (values : List Expr) : List Expr :=
  let groups := values.zipIdx.map fun (e, i) =>
    if l.sep == some i || l.stop == some i || l.output == some i || l.flush == some i then [(e, false)] else (env.templateArg e).getD [(e, false)]
  let starts := groups.foldl (fun (at_, n) g => (at_ ++ [n], n + g.length)) (([] : List Nat), 0)
  let start (i : Nat) := (starts.1[i]?).getD i
  let parts := groups.flatten
  TextLayout.mark
    { sep := l.sep.map start, stop := l.stop.map start
      joined := (List.range parts.length).filter (!starts.1.contains ·)
      holes := (parts.zipIdx.filter (·.1.2)).map (·.2)
      output := l.output.map start, flush := l.flush.map start } :: parts.map (·.1)

/-- The text that the values `values` write one after the other. -/
def TyEnv.writtenText (env : TyEnv) (values : List Expr) : Expr :=
  .call "String" (env.writtenArgs {} values)

/-- The t-string with the arguments `args` as a value, of a type with its number. -/
def TyEnv.templateValue (env : TyEnv) (args : List Expr) : Expr :=
  let parts := env.templateParts (args.drop 1)
  .call (numberedTemplate (templateNumber args)) [.call "String" (TextLayout.mark
    { joined := (List.range parts.length).drop 1, holes := (parts.zipIdx.filter (·.1.2)).map (·.2) } ::
      parts.map (·.1))]

/-- The call of `f`, which the prelude declares, with the bound arguments
`values`, when one of them is a t-string that it writes: `print`, `String` and
`Error` write their arguments, and `raise` an error with its text. An error
writes its text twice, as `String` writes two values, here the second empty. `repr` of a
t-string doesn't say what it holds. -/
def TyEnv.templateWriter (env : TyEnv) (f : Name) (values : List Expr) : Option Expr := do
  let (l, given) := splitLayout values
  guard (given.any fun e => (env.templateArg e).isSome)
  match f, given with
  | "print", _ | "String", _ => return .call f (env.writtenArgs (l.getD {}) given)
  | "Error", _ => return .call f [env.writtenText (given ++ [.str ""])]
  | "$raise", [e] => return .call f [.call "Error" [env.writtenText [e, .str ""]]]
  | "repr", [.call _ [.call _ args]] =>
    guard ((splitLayout args).2.all fun e => e matches .place _ | .str _ | .int _ | .bool _)
    return .call "String" [.str "TString()"]
  | _, _ => none

/-- The bound arguments `args` of the method `m` of a text, which writes them:
`write` takes the parts of a t-string as its arguments, and `format` its text. -/
def TyEnv.writerArgs (env : TyEnv) (m : Name) (args : List Expr) : List Expr :=
  args.flatMap fun e => match env.templateArg e with
    | none => [e]
    | some parts =>
      -- A variable's t-string writes its own parts.
      if m == "write" && e matches .place _ | .transfer _ then [e] else
      if m == "write" then parts.map (·.1) else if m == "format" then [env.writtenText [e]] else [e]

/-- The method `m` of the writer at `p`, of the type `t`, with the bound arguments
`args`. A String is given a t-string alone once, as any one value, although it
has several parts (`writePart`). -/
def TyEnv.writerCall (env : TyEnv) (p : Place) (t : Ty) (m : Name) (args : List Expr) : Expr :=
  let alone := m == "write" && textTy t && match args with
    | [e] => (env.templateArg e).isSome
    | _ => false
  .method p (if alone then writePart else m) (env.writerArgs m args)

end MojoGrimoire.Parse
