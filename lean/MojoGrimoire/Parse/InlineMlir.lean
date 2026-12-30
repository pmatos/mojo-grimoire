import MojoGrimoire.Core.MlirNames
import MojoGrimoire.Parse.InlineMlirText

/-!
Inline MLIR (#2505): `__mlir_type`, `__mlir_attr` and `__mlir_op`.

The rest of the parser reads what they write as ordinary calls. This pass over the tokens
puts these in their place, with names that hold a blank, which no program needs:

- the type `` __mlir_type.index `` is the struct `_MlirIndex` (`MojoGrimoire.Parse.indexerSource`),
  and one of another kind the struct `_MlirOther`, whose values are all alike;
- the constant `` __mlir_attr.`3:index` `` is `_MlirIndex(3)`, and one of another kind `_MlirOther()`;
- the operation `` __mlir_op.`index.OP`[a=e](x, y) `` is a call of the name `mlirCallee`, whose first
  arguments are the attributes, each a call of a name (`mlirAttributeName`), and whose others are the operands;
- the text of an operation, or of a constant with parts in brackets, is a call with the parts of
  the text (`mlirTextName`);
- `mlir_value=e` is the argument `mlirValueOf` of `e`, which is an `Int`.

A text that is none of MLIR is a name that nothing declares.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The operations of the index dialect whose operands or result have another type than an index. -/
def otherIndexOperations : List String := ["cmp", "bool.constant", "casts", "castu"]

/-- What an open bracket of the tokens belongs to: the attributes of an operation, the parts of a text,
each of these inside a call that marks it or not; the argument `mlir_value=e`, which is a call; or anything else. -/
inductive MlirBracket where
  | plain
  | value
  | attributes (marked : Bool)
  | parts (marked : Bool)
  deriving BEq

/-- The tokens of the call `f(` … -/
def callStart (f : Name) : List Tok := [.ident f, .sym "("]

/-- The tokens of the integer `n`. -/
def integerToks (n : Int) : List Tok := if n < 0 then [.sym "-", .int n.natAbs] else [.int n.natAbs]

/-- The tokens of what a text is, or the report of what the model does not read. -/
def mlirToks (text : String) : MlirText → Except String (List Tok)
  | .index (some n) => .ok (callStart machineIndexName ++ integerToks n ++ [.sym ")"])
  | .index none => .ok [.ident machineIndexName]
  | .other => .ok (callStart otherMlirName ++ [.sym ")"])
  | .entries _ => .ok (callStart mlirEntriesName ++ [.str text, .sym ")"])
  | .malformed => .ok [.ident malformedMlir]
  | .outside => .error s!"the text of MLIR `{text}`"

/-- The text of the token `t` of brackets of inline MLIR, if it stands between backticks. The lexer
keeps these there. -/
def quotedText? : Tok → Option String
  | .ident x => if x.startsWith "`" then some (Name.shown x) else none
  | _ => none

/-- Whether the token `t` ends a part in brackets. -/
def endsPart (t : Tok) : Bool := t == .sym "," || t == .sym "]"

/-- The texts of the brackets that the tokens `ts` are in, when these hold nothing else, joined, and the
tokens after the brackets. The type `__mlir_type.index` is a text there too. -/
def joinedTexts : List Token → String → Option (String × List Token)
  | t :: rest, text =>
    if t.tok == .sym "]" then some (text, rest) else
    match quotedText? t.tok, rest with
    | some x, u :: more =>
      if u.tok == .sym "," then joinedTexts more (text ++ x)
      else if u.tok == .sym "]" then some (text ++ x, more) else none
    | none, d :: w :: u :: more =>
      if t.tok == .ident "__mlir_type" && d.tok == .sym "." && w.tok == .ident "index" then
        if u.tok == .sym "," then joinedTexts more (text ++ "index")
        else if u.tok == .sym "]" then some (text ++ "index", more) else none
      else none
    | _, _ => none
  | [], _ => none

/-- Whether the operation `op` is one that the model says nothing about: one of another dialect, or
one with operands or a result of another type. -/
def outsideOperation (op : String) : Bool :=
  match op.dropPrefix? "index." with
  | some k => otherIndexOperations.contains k.toString
  | none => ["pop", "kgen", "lit", "co", "nvvm", "llvm", "arith", "math", "vector", "memref", "scf", "cf", "func", "gpu", "builtin"].any
      fun d => op.startsWith (d ++ ".")

/-- The names in the `%{…}` of the text `s` of an operation: that of an operand, or of a variable whose type stands there. -/
def namesInText (s : String) : List String :=
  ((s.splitOn "%{").drop 1).map fun part =>
    let x := (part.splitOn "}").headD ""
    ((x.dropPrefix? "type_of(").map fun x => (x.dropEnd 1).toString).getD x

/-- Whether `x` is a word that may name a variable. -/
def isPlainWord (x : String) : Bool :=
  !x.isEmpty && x.toList.all (fun c => c.isAlphanum || c == '_') && !x.front.isDigit

/-- Starts the attribute or the part of a text that the tokens `ts` begin with, with the brackets that `inside` makes:
what the brackets are then, the tokens before the rest, and the rest. A text of an operation (`names`) is followed by
the names in it. -/
def startPart (inside : Bool → MlirBracket) (names : Bool) (ts : List Token) : MlirBracket × List Tok × List Token :=
  let isText := inside false == .parts false
  let plain := if isText then (inside false, [], ts) else (inside true, callStart (mlirAttributeName ""), ts)
  match ts with
  | ⟨.sym "]", _⟩ :: _ => (inside false, [], ts)
  | ⟨.ident x, _⟩ :: ⟨.sym "=", _⟩ :: rest => (inside true, callStart (mlirAttributeName x), rest)
  | ⟨t, _⟩ :: rest => match quotedText? t with
    | some text =>
      if !isText || !rest.head?.any (endsPart ·.tok) then plain else
      let used := if names then (namesInText text).flatMap fun x => [.sym ",", .ident (if isPlainWord x then x else malformedMlir)] else []
      (inside false, callStart mlirTextName ++ [.str text, .sym ")"] ++ used, rest)
    | none => plain
  | [] => plain

/-- Whether the tokens `ts` after `Scalar` are those of the type `Int` and of an argument `mlir_value=`. -/
def scalarInt : List Token → Bool
  | a :: b :: c :: d :: e :: _ => [a.tok, b.tok, c.tok, d.tok, e.tok] == [.sym "[", .ident "DType", .sym ".", .ident "int", .sym "]"]
  | _ => false

/-- Whether the tokens `ts` begin with a constant of MLIR that is no index. -/
def otherValue : List Token → Bool
  | a :: d :: x :: _ => a.tok == .ident "__mlir_attr" && d.tok == .sym "." && match x.tok with
    | .ident x => (mlirAttribute (Name.shown x) matches .other)
    | _ => false
  | _ => false

/-- One step of the pass, before the token `t` and the tokens `ts`, inside the brackets `open_`, the innermost first:
the tokens in the place of those that it reads, the brackets then open, and the tokens left. `own` holds the words that
the program gives a meaning of its own. -/
def mlirStep (own : List String) (open_ : List MlirBracket) (t : Token) (ts : List Token) :
    Except String (List Tok × List MlirBracket × List Token) :=
  let plain := Except.ok ([t.tok], open_, ts)
  let valued := match ts with
    | ⟨.ident "mlir_value", _⟩ :: ⟨.sym "=", _⟩ :: _ => !own.contains "mlir_value"
    | _ => false
  let bare (w : String) := if w == "__mlir_type" then .ok ([.ident otherMlirName], open_, ts)
    else .ok (callStart otherMlirName ++ [.sym ")"], open_, ts)
  match t.tok with
  | .sym "[" => .ok ([t.tok], .plain :: open_, ts)
  | .sym "(" | .sym "{" =>
    if let ⟨.ident "__mlir_op", _⟩ :: d :: x :: ⟨.sym ")", _⟩ :: ⟨.sym "(", l⟩ :: rest := ts then
      -- An operation in parentheses is called as one without them.
      if d.tok == .sym "." && !own.contains "__mlir_op" then .ok ([], open_, ⟨.ident "__mlir_op", l⟩ :: d :: x :: ⟨.sym "(", l⟩ :: rest) else plain
    else if valued then .ok (t.tok :: callStart mlirValueOf, .value :: open_, ts.drop 2) else .ok ([t.tok], .plain :: open_, ts)
  | .sym "," => match open_ with
    | .attributes marked :: rest =>
      let (b, more, ts) := startPart .attributes false ts
      .ok ((if marked then [.sym ")"] else []) ++ .sym "," :: more, b :: rest, ts)
    | .parts marked :: rest =>
      let (b, more, ts) := startPart .parts true ts
      .ok ((if marked then [.sym ")"] else []) ++ .sym "," :: more, b :: rest, ts)
    | _ => plain
  | .sym "]" => match open_ with
    | .attributes marked :: rest =>
      let closed := if marked then [.sym ")", .sym ","] else []
      if ts.head?.any (·.tok == .sym "(") then .ok (closed, .plain :: rest, ts.drop 1)
      else .ok (closed ++ callStart mlirUncalled ++ [.sym ")", .sym ")"], rest, ts)
    | .parts marked :: rest => .ok ((if marked then [.sym ")"] else []) ++ [.sym ")"], rest, ts)
    | _ => match ts with
      | ⟨.sym "(", _⟩ :: ⟨.ident "mlir_value", _⟩ :: ⟨.sym "=", _⟩ :: rest =>
        .ok ([t.tok, .sym "("] ++ callStart mlirNoValue, .value :: open_.tail, rest)
      | _ => .ok ([t.tok], open_.tail, ts)
  | .sym ")" | .sym "}" => .ok ((if open_.head? == some .value then [.sym ")"] else []) ++ [t.tok], open_.tail, ts)
  | .ident w =>
    if let (true, ⟨.sym "(", _⟩ :: ⟨.ident "mlir_value", _⟩ :: ⟨.sym "=", _⟩ :: rest) := ((NumTy.ofName? w).isSome || w == "Bool", ts) then
      if w == "Bool" && otherValue rest then .error "a truth value of MLIR" else
      .ok (if w == "Int" then (callStart mlirValueOf, .plain :: open_, rest)
        else (.ident w :: .sym "(" :: callStart mlirNoValue, .value :: open_, rest)) else
    if w == "Scalar" && scalarInt ts then .ok ([.ident "Int"], open_, ts.drop 5) else
    if !mlirWords.contains w || own.contains w then plain else
    match ts with
    | ⟨.sym ".", _⟩ :: ⟨.ident x, _⟩ :: rest =>
      let text := Name.shown x
      if w == "__mlir_type" then do .ok (← match mlirType text with
        | .other => .ok [.ident otherMlirName]
        | .index _ => .ok [.ident (if rest.head?.any (·.tok == .sym "(") then mlirMade else machineIndexName)]
        | k => mlirToks text k, open_, rest)
      else if w == "__mlir_attr" then do .ok (← mlirToks text (mlirAttribute text), open_, rest)
      else if outsideOperation text then .error s!"the operation of MLIR `{text}`"
      else match rest with
        | ⟨.sym "[", _⟩ :: rest =>
          let (b, more, rest) := startPart .attributes false rest
          .ok (callStart (mlirCallee text) ++ more, b :: open_, rest)
        | ⟨.sym "(", _⟩ :: rest => .ok (callStart (mlirCallee text), .plain :: open_, rest)
        | _ => .ok (callStart (mlirCallee text) ++ callStart mlirUncalled ++ [.sym ")", .sym ")"], open_, rest)
    | ⟨.sym "[", _⟩ :: rest =>
      if w == "__mlir_op" then
        let named := (rest.head?.bind (quotedText? ·.tok)).map fun s => ((s.splitOn " ").headD "").replace "\"" ""
        if named.any outsideOperation then .error s!"the operation of MLIR `{named.getD ""}`" else
        let (b, more, rest) := startPart .parts true rest
        .ok (callStart mlirTextCallee ++ more, b :: open_, rest)
      else match joinedTexts rest "", rest with
        | some (text, rest), _ =>
          if w == "__mlir_type" then do .ok (← match mlirType text with
            | .other => .ok [.ident otherMlirName]
            | k => mlirToks text k, open_, rest)
          else do .ok (← mlirToks text (mlirAttribute text), open_, rest)
        | none, ⟨.ident x, _⟩ :: ⟨.sym "]", _⟩ :: rest =>
          if w == "__mlir_type" then .ok ([.ident x], open_, rest)
          else .ok (callStart mlirJoined ++ [.ident x, .sym ")"], open_, rest)
        | none, _ =>
          if w == "__mlir_type" then .error "a type of MLIR with parts in brackets" else
          let (b, more, rest) := startPart .parts false rest
          .ok (callStart mlirJoined ++ more, b :: open_, rest)
    | ⟨.sym "(", _⟩ :: _ => .ok ([.ident mlirMade], open_, ts)
    -- An assignment to the word is one to a name of the library.
    | ⟨.sym op, _⟩ :: _ => if op.endsWith "=" && !["=", "==", "!=", "<=", ">="].contains op then plain else bare w
    | _ => bare w
  | _ => plain

/-- The declarations of the file that the tokens hold, the rest of them in `part`, the last one first, at the depth `depth`
of blocks. -/
def declarationsOf : Nat → List Token → List Token → List (List Token)
  | _, part, [] => [part.reverse]
  | depth, part, t :: ts =>
    let after := match t.tok with
      | .indent _ => depth + 1
      | .dedent => depth - 1
      | _ => depth
    if after == 0 && (t.tok == .newline || t.tok == .dedent) && !ts.head?.any (·.tok matches .indent _) then (t :: part).reverse :: declarationsOf after [] ts
    else declarationsOf after (t :: part) ts

/-- The words of inline MLIR that the tokens `toks` give a meaning of their own. -/
def ownMlirWords (toks : List Token) : List String :=
  let around := ((⟨.newline, 0⟩ : Token) :: toks).zip (toks.zip (toks.drop 1))
  ("mlir_value" :: mlirWords).filter fun w => around.any fun (a, t, c) => t.tok == .ident w &&
    (["var", "ref", "for", "def", "struct", "comptime", "read", "imm", "mut", "deinit", "out", "as", "import"].any (a.tok == .ident ·) ||
      c.tok == .sym ":" && a.tok != .sym "[" && a.tok != .ident "raises" ||
      c.tok == .sym "=" && w != "mlir_value" && (a.tok matches .indent _ | .newline))

/-- The tokens `toks` of a file with inline MLIR as calls, and the first text or operation of it that the
model does not read. -/
def withInlineMlir (toks : List Token) : List Token × Option SyntaxError :=
  if !toks.any fun t => match t.tok with | .ident w => w == "mlir_value" || w.startsWith "__mlir_" && mlirWords.contains w | _ => false then (toks, none) else
  let parts := declarationsOf 0 [] toks
  -- A name that the file declares hides one everywhere, and any other only where it is declared.
  let ofFile := (parts.flatMap fun part => ownMlirWords (part.take 3)) ++ (ownMlirWords toks).filter (· == "mlir_value")
  let rec go (own : List String) : Nat → List MlirBracket → List Token → List Token → List Token × Option SyntaxError
    | 0, _, done, ts => (done.reverse ++ ts, none)
    | _, _, done, [] => (done.reverse, none)
    | n + 1, open_, done, t :: ts =>
      match mlirStep own open_ t ts with
      | .ok (new, open_, rest) => go own n open_ ((new.map (⟨·, t.line⟩)).reverse ++ done) rest
      | .error what => (done.reverse ++ t :: ts, some ⟨t.line, "outside the subset: " ++ what⟩)
  parts.foldl (init := ([], none)) fun (done, wrong) part =>
    if wrong.isSome then (done ++ part, wrong) else
    let (part, wrong) := go (ofFile ++ ownMlirWords part) part.length [] [] part
    (done ++ part, wrong)

end MojoGrimoire.Parse
