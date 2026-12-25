import MojoGrimoire.Core.TypeText
import MojoGrimoire.Core.StringCase
import MojoGrimoire.Core.StringAffix
import MojoGrimoire.Core.TextSearch
import MojoGrimoire.Core.Graphemes
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.TextBytes
import MojoGrimoire.Interp.TextViews
import MojoGrimoire.Interp.Writers

/-!
The stored String operations. Their arguments have been evaluated,
including any effect on a borrowed receiver. An append changes its
destination only after reading both operands.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- Load a borrowed argument at the call, after evaluating the others. -/
def Arg.read : Arg → EvalM Value
  | .place r | .temp r | .tempWith r _ _ => readRef r
  | .value v => pure v

/-- The cell that an argument passed by reference names: a place or a
temporary, which a `mut` parameter changes. -/
def Arg.cell : Arg → Option Ref
  | .place r | .temp r | .tempWith r _ _ => some r
  | .value _ => none

/-- The text of a String argument. -/
def Arg.text (a : Arg) : EvalM String := do
  let .string text ← a.read | stuck "expected a String"
  pure text

/-- What the operand of the operation `op` holds: a text, or the one that
the bytes it views spell. Bytes that spell none have the message of an error
when they are checked, and make a text that the model has no value for when
they are not, or have marks in their place. -/
def Arg.operand (op : StringOp) (a : Arg) : EvalM (Except String String) := do
  let checked ← match op with
    | .text (.decode checked) | .view (.decode checked) => pure (some checked)
    | .text .decodeLossy => pure none
    | _ => return .ok (← a.text)
  let .list es _ ← shownList (← a.read) | stuck "expected a view of bytes"
  let bytes ← es.toList.mapM fun
    | .num n => pure (n.toInt?.getD 0)
    | v => asInt v
  let bytes : ByteArray := ⟨(bytes.map (·.toNat.toUInt8)).toArray⟩
  let some checked := checked | return .ok (decodeLossily bytes)
  match decodeUtf8 bytes with
  | .ok text => pure (.ok text)
  | .error i =>
    if checked then pure (.error s!"invalid UTF-8 at byte index {i}")
    else throw (.outside "a text of bytes that are not UTF-8")

/-- The number of non-overlapping occurrences of the nonempty `sub` in
`s`, from the left, given `n` steps, as many as `s` has characters. -/
def countIn (sub : List Char) : Nat → List Char → Nat
  | 0, _ | _, [] => 0
  | n + 1, s@(_ :: rest) =>
    if sub.isPrefixOf s then 1 + countIn sub n (s.drop sub.length) else countIn sub n rest

/-- The occurrences of `sub` in `text` that `count` gives: the empty
text occurs once more than `text` has bytes. -/
def stringCount (text sub : String) : Nat :=
  if sub.isEmpty then text.utf8ByteSize + 1 else countIn sub.toList text.length text.toList

/-- Whether `text` is in the case `upper` says, as `isupper` or
`islower`: no character changes in that case, and one changes in the
other. Each character converts on its own to a nonempty text, so the
whole text changes exactly when one of its characters does. -/
def stringIsCase (upper : Bool) (text : String) : Bool :=
  let (same, other) := if upper then (stringUpper, stringLower) else (stringLower, stringUpper)
  same text == text && other text != text

/-- `text` repeated `n` times, empty for a count below one or for empty
`text`. A result of more bytes than the `fuel` left stops the run. -/
def stringRepeat (fuel : Nat) (text : String) (n : Int) : EvalM String := do
  if text.isEmpty then return ""
  if fuel < n.toNat * text.utf8ByteSize then fail .outOfFuel
  pure (Nat.repeat (· ++ text) n.toNat "")

/-- `text` padded to `width` bytes on the side `side` says, with the
first character of `fill`, or `text` itself when it is that wide. An
empty fill fails as an index out of bounds. A fill that starts past
ASCII pads with its first byte alone, which is not text, so it is
outside the subset. Padding of more bytes than the `fuel` left stops
the run. -/
def stringJustify (fuel : Nat) (side : JustifySide) (text fill : String) (width : Int) :
    EvalM String := do
  let len := text.utf8ByteSize
  if width ≤ len then return text
  let some c := fill.toList.head? | fail .indexOutOfBounds
  unless c.toNat < 128 do throw (.outside "a fill that does not start with an ASCII character")
  let pad := width.toNat - len
  if fuel < pad then fail .outOfFuel
  let left := match side with
    | .right => pad
    | .left => 0
    | .center => pad / 2
  pure (("".pushn c left ++ text).pushn c (pad - left))

/-- The characters `s` with each non-overlapping occurrence of the
nonempty `old` replaced by `new`, from the left, given `n` steps, as
many as `s` has characters. -/
def replaceIn (old new : List Char) : Nat → List Char → List Char
  | 0, s => s
  | _, [] => []
  | n + 1, s@(c :: rest) =>
    if old.isPrefixOf s then new ++ replaceIn old new n (s.drop old.length)
    else c :: replaceIn old new n rest

/-- `text` with each non-overlapping occurrence of `old` replaced by
`new`, from the left. The empty text occurs before each character, but
not at the end, so `"ab"` gives `-a-b` for `-`, and empty text stays
empty (`string-members/replace_*`). -/
def stringReplace (text old new : String) : String :=
  if old.isEmpty then String.join (text.toList.map fun c => new.push c)
  else String.ofList (replaceIn old.toList new.toList text.length text.toList)

/-- Whether the value `v` is a struct or a pointer, or holds one, which `join` and
`format` would write by its own writer, not modelled here yet. -/
def Value.hasStruct : Value → Bool
  | .struct .. | .pointer _ => true
  | .list es _ => es.toList.attach.any fun ⟨v, _⟩ => v.hasStruct
  | _ => false
decreasing_by simp only [Value.list.sizeOf_spec]; have := Value.sizeOf_elem ‹_›; omega


/-- The function that writes to the writer `w` what `repr` gives for a value of the
type `t`, a parameter of its own (`Core.reprWriter`). -/
def reprCall (t : Ty) : FunDecl :=
  ⟨"$repr", [⟨.read, "x", t⟩, ⟨.mutable, "w", .struct writerName⟩], .noneType,
    [.expr (.call (functionName reprWriter [Print.tyText t]) [.place (.var "x"), .place (.var "w")])], none, false⟩

/-- The text of `repr` for the value `v` of the type `t`, as `{!r}` writes it
(`string-literals/repr_*`). -/
def writtenRepr (call : GetterCall) (t : Ty) (v : Value) : EvalM String := do
  if !(v matches .struct .. | .list ..) then return String.join v.reprPieces
  collected .text fun w => do
    let x ← alloc v
    discard (call (reprCall t) [.arg (.place x), .arg (.place w)] [] [] [])
    discard (take x)

/-- The value `v`, or the text that it holds when it is a `StaticString`, and the
one that a `Codepoint` is written as. -/
def heldText : Value → Value
  | .struct "StaticString[]" [(_, v)] => v
  | v@(.struct "Codepoint[]" [(_, .num n)]) => (n.toInt?.map fun n => Value.string (Char.ofNat n.toNat).toString).getD v
  | v => v

/-- `format` of the template `text` with the arguments `args` of the
types `ts`: each field writes its argument as `print` does, or its
representation for `{!r}`. A template error is raised (`formatTemplate`).
A field gives a new String the text of its argument (`collected`), which
`call` writes, for `{!r}` by the function that the program has for it
(`reprCall`). -/
def stringFormat (call : GetterCall) (text : String) (ts : List Ty) (args : List Arg) :
    EvalM (Except String Value) := do
  match formatTemplate text args.length with
  | .error msg => pure (.error msg)
  | .ok pieces =>
    let parts ← pieces.mapM fun
      | .text s => pure s
      | .field i repr => do
        let some a := args[i]? | stuck "a format field past its arguments"
        let v ← a.read
        if !repr then return ← writtenText call .text (heldText v)
        writtenRepr call (ts.getD i .unknown) v
    pure (.ok (.string (String.join parts)))

/-- `join` of the elements `es` with the text `sep` between them, each
written as `print` writes it. All are written once to find how long the text is
(`countedLong`). A long one takes each once more. A short one takes the first so,
and each other one twice, since `sep` and it are two values (`writeValues`). -/
def stringJoin (call : GetterCall) (sep : String) (es : List Value) : EvalM String := do
  let es := es.map heldText
  if !es.any Value.hasStruct then return sep.intercalate (es.map Value.show)
  let long ← countedLong call (sep.utf8ByteSize * (es.length - 1)) es
  collected (if long then .buffer else .text) fun w => es.zipIdx.forM fun (v, i) =>
    writeValues call w (if i == 0 then [v] else [.string sep, v]) (i != 0)

/-- What the operation `op` gives for `text` with the values `vs` of its
other arguments, or the message of the error that it raises (#1820). -/
def textValue (op : TextOp) (text : String) (vs : List Value) : EvalM (Except String Value) := do
  match op, vs with
  | .find last _, [.string sub, start] =>
    let at? := textFind text sub (← asInt start) last
    pure (.ok (.struct (optionalName "Int") [(heldField, .packed (at?.toList.map fun (i : Nat) => .int i))]))
  | .contains, [.string sub] => pure (.ok (.bool (textFind text sub 0 false).isSome))
  | .isSpace, [] => pure (.ok (.bool (onlySpace text)))
  | .isPrintable, [] => pure (.ok (.bool (onlyPrintable text)))
  | .countGraphemes, [] => pure (.ok (.int (graphemes text).length))
  | .ord, [] => pure ((textOrd text).map fun n => .int n)
  | .ascii, [] => pure (.ok (.string (textAscii text)))
  | .isNewline, [] => pure (.ok (.bool (onlyNewlines text)))
  | .isBoundary, [i] =>
    let i ← asInt i
    pure (.ok (.bool (0 ≤ i && (splitBytes text.toList i.toNat).isSome)))
  | .decode _, [] | .decodeLossy, [] => pure (.ok (.string text))
  | .integer, [base] => pure ((integerOfText text (← asInt base)).map .int)
  | .float, [] => pure ((floatOfText text).map fun x => .ofNumber (.float x))
  | _, _ => stuck "unexpected arguments to an operation on text"

/-- The value of the operation `op` on a list of views, the argument `self`. -/
def gatherValue (op : GatherOp) (self : Arg) (rest : List Arg) : EvalM Value := do
  match op, rest with
  | .empty _, [] => pure (.list (.ofList []) 0)
  | .made, [] => self.read
  | .has, [view] =>
    let .list es _ ← self.read | stuck "expected a list of views"
    let text ← view.text
    pure (.bool (es.toList.any fun
      | .string t => t == text
      | _ => false))
  | .put, [view] =>
    let some r := self.cell | stuck "a list of views without a location"
    let .list es _ ← readRef r | stuck "expected a list of views"
    writeRef r (.list (es.push (.string (← view.text))) (es.length + 1))
    pure .none
  | _, _ => stuck "unexpected arguments to an operation on a list of views"

/-- Apply the selected operation with the `fuel` left. Return a
conversion error as data until the call has released the arguments it
borrowed. -/
def stringValue (fuel : Nat) (call : GetterCall) (op : StringOp) (args : List Arg) : EvalM (Except String Value) := do
  let self :: rest := args | stuck "String operation without a receiver"
  if let .gather op := op then return .ok (← gatherValue op self rest)
  if let .text .character := op then
    let .num n ← self.read | stuck "expected the number of a character"
    let n := (n.toInt?.getD 0).toNat
    let held := if n.isValidChar then [characterValue n] else []
    return .ok (.struct (optionalName "Codepoint") [(heldField, .packed held)])
  let .ok text ← self.operand op | return (← self.operand op).map .string
  match op, rest with
  | .copy, [] => pure (.ok (.string text))
  | .upper, [] => pure (.ok (.string (stringUpper text)))
  | .lower, [] => pure (.ok (.string (stringLower text)))
  | .byteLength, [] => pure (.ok (.int text.utf8ByteSize))
  | .truth, [] => pure (.ok (.bool (!text.isEmpty)))
  | .toInt, [] => pure ((integerOfText text).map Value.int)
  | .add, [other] => pure (.ok (.string (text ++ (← other.text))))
  | .change op, [arg] =>
    let some r := self.cell | stuck "a change of a text without a location"
    let text ← match op, heldText (← arg.read) with
      | .character, .string c => pure (text ++ c)
      | .character, _ => stuck "expected a character"
      | .reserve, _ => pure text
    writeRef r (.string text)
    pure (.ok .none)
  | .append, [other] =>
    let some r := self.cell | stuck "append without a location"
    writeRef r (.string (text ++ (← other.text)))
    pure (.ok .none)
  | .compare test, [other] =>
    let some result := ordered test (compare text (← other.text)) | stuck "expected a comparison"
    pure (.ok (.bool result))
  | .startsWith, [other, start, stop] | .endsWith, [other, start, stop] =>
    let word ← other.text
    let first ← asInt (← start.read)
    let last ← asInt (← stop.read)
    pure (.ok (.bool (stringAffixMatches text word first last (op matches .endsWith))))
  | .count, [sub] => pure (.ok (.int (stringCount text (← sub.text))))
  | .countCodepoints, [] => pure (.ok (.int text.length))
  | .isUpper, [] => pure (.ok (.bool (stringIsCase true text)))
  | .isLower, [] => pure (.ok (.bool (stringIsCase false text)))
  | .isAsciiDigit, [] => pure (.ok (.bool (!text.isEmpty && text.all Char.isDigit)))
  | .repeat, [n] => pure (.ok (.string (← stringRepeat fuel text (← asInt (← n.read)))))
  | .justify side, [width, fill] =>
    pure (.ok (.string (← stringJustify fuel side text (← fill.text) (← asInt (← width.read)))))
  | .replace, [old, new] => pure (.ok (.string (stringReplace text (← old.text) (← new.text))))
  | .join _, [elems] => do
    let .list es _ ← elems.read | stuck "join of a value that is not a list"
    pure (.ok (.string (← stringJoin call text es.toList)))
  | .format ts, args => stringFormat call text ts args
  | .text op, args => do textValue op text (← args.mapM (·.read))
  | .pieces op lasting, args => do pure (.ok (← pieceValues op lasting text (← args.mapM (·.read))))
  | .iter op, [] => iterValue op text fun rest => do
    let some r := self.cell | stuck "an iterator without a location"
    writeRef r (.string rest)
  | .view op, args => do pure (.ok (← viewValue op text (← args.mapM (·.read))))
  | _, _ => stuck "unexpected arguments to a String operation"

/-- Evaluate an ordinary argument list, preserving the lifetime of a
temporary receiver through the operation and releasing it on failure. -/
def stringResult (fuel : Nat) (call : GetterCall) (op : StringOp) (prepare : EvalM (List Pending))
    (load : List Pending → EvalM (List Arg)) (drop : EvalM Unit)
    (finish : List Pending → EvalM Value → List Arg → EvalM Unit) : EvalM Result := do
  let ps ← prepare
  let args ← load ps
  drop
  let r ← stringValue fuel call op args
  finish ps (pure (r.toOption.getD .none)) args
  match r with
  | .ok v => viewResult op v
  | .error msg => throw (raiseText msg)

end MojoGrimoire.Interp
