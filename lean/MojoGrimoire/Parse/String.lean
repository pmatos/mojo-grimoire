import MojoGrimoire.Parse.Representation
import MojoGrimoire.Check.HashCalls
import MojoGrimoire.Check.SpanMembers
import MojoGrimoire.Parse.ForeignTexts
import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.TextValues

/-!
Select operations of the prelude String using the type of the receiver.
Only inference knows whether a call under a postfix gives a String
value or a location. Keep such a call at the point where it is used.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A call used as a receiver stays a call. Its result need not have
a location. A place stays a place, to be read with the other arguments. -/
def stringReceiver : Place → Expr
  | .deref _ e => e
  | p => .place p

/-- A subscript on a user type can itself supply a String to a
postfix. Preserve its getter as the operand, with the same timing
as a subscript in the argument list. -/
def TyEnv.stringGetter (prog : Program) (env : TyEnv) : Place → Option Expr
  | .index p i => do
    let (s, fd) ← declaredMethod prog (env.placeTy prog p) (getterOf i)
    guard (fd.result == .string)
    return .call (methodCallee s (getterOf i)) [.place p, indexValue i]
  | _ => none

/-- Supply the byte bounds left implicit in an affix test. Retain the
written arguments of a malformed call for its arity check. -/
def affixBounds : List Expr → List Expr
  | [word] => [word, .int 0, .int (-1)]
  | [word, start] => [word, start, .int (-1)]
  | args => args

/-- Supply the fill of a padding method, a space, when the call omits
it. Retain the written arguments of a malformed call for its arity
check. -/
def justifyFill : List Expr → List Expr
  | [width] => [width, .str " "]
  | args => args

/-- Supply the value of the last parameter of a call that leaves it out: the
start of a search, or the base of a number. Retain the written arguments of a
malformed call for its arity check. -/
def textDefaults : TextOp → List Expr → List Expr
  | .find .., [sub] => [sub, .int 0]
  | .integer, [] => [.int 10]
  | _, args => args

/-- The name of the form of `split` that takes `n` arguments by position, a
separator and a limit after it. -/
def splitForm : Nat → Name
  | 0 => splitMethod false false
  | 1 => splitMethod true false
  | _ => splitMethod true true

/-- Borrow the receiver and arguments, including a bare transfer.
The mutable receiver of an append is a location. An `operator` on a
literal has a callee of its own, since only the operator is overloaded. The
operands of the numbers `views` are views of a text. -/
def stringCall (m : Name) (receiver : Expr) (args : List Expr) (literal := false)
    (operator := false) (views : List Nat := []) : Expr × Option Ty :=
  let callee := if !literal then stringCallee m
    else if operator then literalOperatorCallee m else stringLiteralCallee m
  let op := stringOp callee
  let args := match op with
    | some .startsWith | some .endsWith => affixBounds args
    | some (.justify _) => justifyFill args
    | some (.text op) => textDefaults op args
    | some (.pieces .lines _) => if args.isEmpty then [.bool false] else args
    | _ => args
  (.call (viewedCallee callee views) ((receiver :: args).map borrowedTransfer), op.map (·.signature.result))

/-- Whether a value of type `t` can be an argument of the writer of text
`m`: `format` takes any value that can be written, and `join` a list, an array or a view of one whose elements can be written and copied. A list literal of
list literals, whose elements have no type yet, fits no `join`
(`string-literals/join_*`, `format_*`). -/
def textWriterFits (prog : Program) (m : Name) (e : Expr) (t : Ty) : Bool :=
  if m == "format" then printable prog t else
  match t with
  | .list u | .array u _ | .listIter u (.view _) =>
    t != textSpan && printable prog u && copyingOf prog u != .none && !(e matches .list _ (.list .. :: _))
  | _ => false

/-- The method name of `m` on text with the arguments `args` of the
inferred types `ts`, which names a writer of text with the types of its
arguments when they fit it (`textWriterMethod`), and is `m` otherwise. -/
def textWriterName (prog : Program) (m : Name) (args : List Expr) (ts : List (Option Ty)) : Name :=
  if ["strip", "lstrip", "rstrip"].contains m && !args.isEmpty then stripChars m else
  if m == "split" then splitForm args.length else
  if m != "join" && m != "format" then m else
  let fits := (args.zip ts).mapM fun (e, t) => t.filter (textWriterFits prog m e)
  (fits.bind (textWriterMethod m)).getD m

/-- The inferred text `r` as a `String`: a copy of a view or of a text for
C, and what a `StaticString` holds. -/
def ownText (r : Expr × Option Ty) : Expr × Option Ty :=
  if r.2.any isTextSpan then (.call "String" [r.1], some .string) else textOf (writtenForeign r)

/-- Whether the inferred `e` is the name of several functions. -/
def isSeveralRef : Expr → Bool
  | .funRef f => isAmbiguousName f
  | _ => false

/-- Whether the text `e` is a literal that asks `format` for no `repr`. -/
def plainFormat (e : Expr) : Bool :=
  match e with
  | .str s => (s.splitOn "!r").length == 1
  | _ => false

/-- A method of a receiver of type `t`, a text, with arguments of the types
`ts`. The copy
of a literal is a literal of the same text, and a slice of one is as
ambiguous as a String's (#238). The `__hash__` of a String takes it into the
hasher given (#1770). A method that gives a view gives a `StaticString` when
the text is a literal or a `StaticString` itself, and one that cuts it a list
of them (#1820). The name of several functions has no type that `format` could take. -/
def receiverCall (t : Option Ty) (m : Name) (receiver : Expr) (args : List Expr)
    (operator := false) (ts : List (Option Ty) := []) : Expr × Option Ty :=
  if m.startsWith "format$" && ts.any (·.any isForeignText) && !plainFormat receiver then
    (.call unnamedRepr [receiver], some .string) else
  if m == "format" && args.any isSeveralRef then (.call chainMisfit [], none) else
  let (args, ts) := if m.startsWith "format$" then ((args.zip ts).map ownText).unzip else (args, ts)
  let views := (ts.zipIdx 1).filterMap fun (u, i) => if u.any isTextSpan then some i else none
  let lasting (r : Expr × Option Ty) :=
    if r.2 == some textSpan then staticOf (.call "String" [r.1]) else r
  let m := if textTy t && t != some .string && ((PieceOp.ofMethod m).isSome || (IterOp.ofMethod m).isSome) then m ++ lastingMark
    else m
  match t, m, args with
  | some .string, "__hash__", [h] => (.call "$hash$String" [h, receiver], some .noneType)
  | some (.str s), _, _ =>
    if (sliced m).isSome then stringCall m receiver args else
    let (e, r) := stringCall m receiver args true operator views
    let r := (StringOp.ofMethod m).bind (·.literalResult [some (.str s)]) <|> r
    if m.contains '$' && m.endsWith "$chars" || !m.contains '$' then lasting (e, r) else (e, r)
  | some (.struct _), _, _ => lasting (stringCall m (textOf (receiver, t)).1 args (views := views))
  | some (.listIter ..), _, _ => stringCall m receiver args (views := 0 :: views)
  -- `write` takes a value of any type that can be written.
  | _, _, _ => stringCall m receiver args (views := if m == "write" then [] else views)

/-- The expression `e` as one whose value nothing keeps: the list that a text
is cut into then needs no place, as if its parts never died (#1820). -/
def unkeptPieces : Expr → Expr
  | .call f args =>
    let (g, views) := viewedArgs f
    if stringOp f matches some (.pieces _ false) then .call (viewedCallee (g ++ lastingMark) views) args
    else .call f args
  | e => e

/-- Whether the method `m` of a receiver of the type `t` is an operation on
its text. -/
def textMethod (t : Option Ty) (m : Name) : Bool :=
  textTy t && !(StringOp.ofMethod m).any (·.onlyView) || viewsText t && onView m

/-- The subscript with the one index `i` of the receiver of the type `t`, a
text: which unit it counts is not said. A view has no message for that. -/
def textIndex (t : Option Ty) (receiver i : Expr) : Expr × Option Ty :=
  if textTy t then stringCall "__getitem__" receiver [i]
  else (.call (noMatchName (stringCallee "__getitem__")) [receiver, i], none)

/-- The inferred value `r` in a hole of a t-string, which is typed by itself: a method named without a call stays
one, the name of several functions has no meaning, and the name of a type is no value (#1820). -/
def TyEnv.holeValue (prog : Program) (env : TyEnv) (r : Expr × Option Ty) : Expr :=
  match r with
  | (e@(.place (.field ..)), _) => e
  | (_, some (.struct s)) => match typeValue? s with
    | some x => .list (indexErrorType (.typeAsValue x)) []
    | none => env.printArg prog r
  | r => env.printArg prog (unsettledElement r)

/-- The arguments `args` of `print` or `String`, each as `TyEnv.printArg` or `TyEnv.holeValue` gives it. -/
def TyEnv.printArgs (prog : Program) (env : TyEnv) (args : List (Expr × Option Ty)) : List Expr :=
  let (l, values) := splitLayout (args.map (·.1))
  let first := args.length - values.length
  args.zipIdx.map fun (arg, i) =>
    let hole := i ≥ first && l.any (·.holes.contains (i - first))
    borrowedTransfer (if hole then env.holeValue prog arg else env.printArg prog arg)

/-- The prelude String joins writable values. A conversion in the other
direction is a method of its String operand. Resolve the name first so
a declaration named `String`, `Int` or `Bool` takes precedence. -/
def TyEnv.stringConversion (prog : Program) (env : TyEnv) (f : Name)
    (args : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  guard (f == "String" || f == "Int" || f == "Bool")
  guard (builtinName prog f)
  if f == "String" then
    return (.call f (env.printArgs prog args.get), some .string)
  let [(e, t)] := args.get | none
  if f == "Int" && t.any isPointer then
    let p := match e with
      | .place p => p
      | e => .deref "$refPointer" e
    return (.method p pointerAddress [], some .int)
  guard (textTy t || viewsText t)
  return receiverCall t (if f == "Int" then "__int__" else "__bool__") e []

/-- A computed String or an Int that is read from its text supplies
fresh mutable storage for a reference binding. A String place or a
reference returned by a call still aliases the original location. -/
def TyEnv.stringTemporary (prog : Program) (env : TyEnv) (e : Expr) (t : Option Ty) : Bool :=
  let converted := match e with
    | .call f _ => (stringOp f matches some .toInt | some (.text .integer) | some (.text .ord))
    | _ => false
  converted || (t == some .string && !(e matches .place _) && !env.refResult prog e)

end MojoGrimoire.Parse
