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
  the text (`mlirTextName`).

A text that is none of MLIR is a name that nothing declares. `Int(mlir_value=e)` is a call as any other here, since only
what `Int` means in the program tells what it is (`MojoGrimoire.Parse.withIndexValues`,
`MojoGrimoire.Comptime.namedIndexValue?`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The operations of the index dialect whose operands or result have another type than an index. -/
def otherIndexOperations : List String := ["cmp", "bool.constant", "casts", "castu"]

/-- What an open bracket of the tokens belongs to: the attributes of an operation, the parts of a text,
each of these inside a call that marks it or not; or anything else. -/
inductive MlirBracket where
  | plain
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

/-- Whether a word between the tokens `before` and `after` is declared there. -/
def declaresWord (before after : Tok) : Bool :=
  after != .sym "." && (
    ["var", "ref", "for", "def", "struct", "comptime", "read", "imm", "mut", "deinit", "out", "as", "import"].any (before == .ident ·) ||
    after == .sym ":" && before != .sym "[" && before != .ident "raises" ||
    after == .sym "=" && (before matches .indent _ | .newline))

/-- Whether a word between the tokens `before` and `after` is only a name: that of a member, of an argument or of what
is declared there. -/
def onlyNames (before after : Tok) : Bool :=
  before == .sym "." || declaresWord before after || after == .sym "=" && ["(", ",", "["].any (before == .sym ·)

/-- One step of the pass, before the token `t` and the tokens `ts`, inside the brackets `open_`, the innermost first:
the tokens in the place of those that it reads, the brackets then open, and the tokens left. `own` holds the words that
the program gives a meaning of its own, and `before` is the token before `t`. -/
def mlirStep (own : List String) (open_ : List MlirBracket) (before : Tok) (t : Token) (ts : List Token) :
    Except String (List Tok × List MlirBracket × List Token) :=
  let plain := Except.ok ([t.tok], open_, ts)
  let bare (w : String) := if w == "__mlir_type" then .ok ([.ident otherMlirName], open_, ts)
    else .ok (callStart otherMlirName ++ [.sym ")"], open_, ts)
  match t.tok with
  | .sym "(" | .sym "{" =>
    if let ⟨.ident "__mlir_op", _⟩ :: d :: x :: ⟨.sym ")", _⟩ :: ⟨.sym "(", l⟩ :: rest := ts then
      -- An operation in parentheses is called as one without them.
      if d.tok == .sym "." && !own.contains "__mlir_op" then .ok ([], open_, ⟨.ident "__mlir_op", l⟩ :: d :: x :: ⟨.sym "(", l⟩ :: rest) else plain
    else .ok ([t.tok], .plain :: open_, ts)
  | .sym "[" => .ok ([t.tok], .plain :: open_, ts)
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
    | _ => .ok ([t.tok], open_.tail, ts)
  | .sym ")" | .sym "}" => .ok ([t.tok], open_.tail, ts)
  | .ident w =>
    if !mlirWords.contains w || own.contains w || onlyNames before ((ts.head?.map (·.tok)).getD .newline) then plain else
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

/-- The declaration that the tokens begin with, its line and the block under it, after its part `done`, the last token
first, at the depth `depth` of blocks, and the tokens after it. -/
def firstDeclaration : Nat → List Token → List Token → List Token × List Token
  | _, done, [] => (done.reverse, [])
  | depth, done, t :: ts =>
    let after := match t.tok with
      | .indent _ => depth + 1
      | .dedent => depth - 1
      | _ => depth
    if after == 0 && (t.tok == .newline || t.tok == .dedent) && !ts.head?.any (·.tok matches .indent _) then ((t :: done).reverse, ts)
    else firstDeclaration after (t :: done) ts

/-- The declarations of the file that the tokens hold, at most `n`. -/
def declarationsOf : Nat → List Token → List (List Token)
  | _, [] => []
  | 0, ts => [ts]
  | n + 1, ts => let (part, rest) := firstDeclaration 0 [] ts; part :: declarationsOf n rest

/-- The words of inline MLIR among the names that the tokens declare after one of the words `by_`, up to a `=`, an `in`, a `:`,
brackets or the end of the line: several, as in `var a, b = …`. `on` tells whether such a word stands before the tokens. -/
def wordsAfter (by_ : List String) (on : Bool) : List Token → List String
  | [] => []
  | t :: ts =>
    let next := (ts.head?.map (·.tok)).getD .newline
    match t.tok with
    | .ident w =>
      if by_.contains w then wordsAfter by_ (next != .sym "[") ts
      else (if on && mlirWords.contains w && next != .sym "." then [w] else []) ++ wordsAfter by_ (on && !["in", "for", "if"].contains w) ts
    | .sym s => wordsAfter by_ (on && !["=", ":", "["].contains s) ts
    | _ => wordsAfter by_ false ts

/-- The words of inline MLIR that the tokens `toks` give a meaning of their own by themselves, as `x: T` does. -/
def wordsTyped (toks : List Token) : List String :=
  let around := ((⟨.newline, 0⟩ : Token) :: toks).zip (toks.zip (toks.drop 1))
  mlirWords.filter fun w => around.any fun (a, t, c) => t.tok == .ident w && declaresWord a.tok c.tok

/-- Whether the line `line` starts with one of the words `words`. -/
def lineStarts (words : List String) (line : List Token) : Bool :=
  words.any fun w => line.head?.any (·.tok == .ident w)

/-- The words that start a line with a block, which may stand on the line itself. -/
def headWords : List String :=
  ["def", "struct", "trait", "for", "while", "if", "elif", "else", "try", "except", "finally", "with", "match", "case", "guard"]

/-- The line `line` up to the `:` before its block, if it has one, and what stands on it after that. -/
def lineHead (line : List Token) : List Token × List Token :=
  let starts := lineStarts headWords (if lineStarts ["comptime"] line then line.drop 1 else line)
  if starts then go 0 [] line else (line, [])
where
  /-- Takes the tokens up to the first `:` outside of `depth` brackets, after `done`, the last first. -/
  go (depth : Nat) (done : List Token) : List Token → List Token × List Token
    | [] => (done.reverse, [])
    | t :: ts => match t.tok with
      | .sym s =>
        if s == ":" && depth == 0 then ((t :: done).reverse, ts) else
        go (if ["(", "[", "{"].contains s then depth + 1 else if [")", "]", "}"].contains s then depth - 1 else depth) (t :: done) ts
      | _ => go depth (t :: done) ts

/-- The words that the line `line` gives a meaning of their own in the block around it: the name of a declaration, a variable
or a constant. -/
def wordsAround (line : List Token) : List String :=
  let assigned := match line.map (·.tok) with
    | .ident w :: .sym s :: _ => mlirWords.contains w && (s == "=" || s == ":")
    | _ => false
  if assigned then mlirWords.filter fun w => lineStarts [w] line
  else if lineStarts ["def", "struct", "trait"] line then wordsTyped (line.take 3)
  else wordsAfter ["var", "ref", "comptime", "import"] false line

/-- The words that the line `line` gives a meaning of their own in itself and in the block under it: parameters, and the
variables of a loop, a `with` or an `except`. -/
def wordsUnder (line : List Token) : List String :=
  if lineStarts ["def", "struct", "trait", "comptime"] line && !lineStarts ["for", "if"] (line.drop 1) then
    wordsTyped ((line.drop 2).map fun t => if t.tok == .sym "[" then { t with tok := .sym "(" } else t)
  else wordsAfter ["for", "as", "except"] false line ++ wordsTyped (line.drop 1)

/-- The tokens of one line as calls, and the first text or operation of it that the model does not read. `n` bounds the
steps. -/
def mlirLine (own : List String) (n : Nat) (open_ : List MlirBracket) (done : List Token) :
    List Token → List Token × Option SyntaxError
  | [] => (done.reverse, none)
  | t :: ts => match n with
    | 0 => (done.reverse ++ t :: ts, none)
    | n + 1 => match mlirStep own open_ ((done.head?.map (·.tok)).getD .newline) t ts with
      | .ok (new, open_, rest) => mlirLine own n open_ ((new.map (⟨·, t.line⟩)).reverse ++ done) rest
      | .error what => (done.reverse ++ t :: ts, some ⟨t.line, "outside the subset: " ++ what⟩)

/-- The tokens `toks` of a block as calls, and the first text or operation of it that the model does not read. `own` holds
the words that the program gives a meaning of their own around the block. A member of a type (`members`) gives a word none. `n`
bounds the depth of blocks. -/
def mlirBlock (n : Nat) (members : Bool) (own : List String) (toks : List Token) : List Token × Option SyntaxError :=
  match n with
  | 0 => (toks, none)
  | n + 1 =>
    let parts := (declarationsOf toks.length toks).map fun part => part.span fun t => !(t.tok matches .indent _)
    let own := own ++ if members then [] else parts.flatMap fun (line, _) => wordsAround (lineHead line).1
    let (done, wrong) := parts.foldl (init := ([], none)) fun (done, wrong) (line, block) =>
      let (line, rest) := lineHead line
      if wrong.isSome then (block :: rest :: line :: done, wrong) else
      let own := own ++ wordsUnder line
      let under := mlirBlock n (lineStarts ["struct", "trait"] line) own
      match mlirLine own line.length [] [] line, block with
      | (new, none), start :: block =>
        let (block, wrong) := under block
        ((start :: block) :: rest :: new :: done, wrong)
      | (new, none), [] =>
        let (rest, wrong) := under rest
        (rest :: new :: done, wrong)
      | (new, wrong), block => (block :: rest :: new :: done, wrong)
    (done.reverse.flatten, wrong)

/-- The tokens `toks` of a file with inline MLIR as calls, and the first text or operation of it that the
model does not read. -/
def withInlineMlir (toks : List Token) : List Token × Option SyntaxError :=
  if !toks.any fun t => match t.tok with | .ident w => w.startsWith "__mlir_" && mlirWords.contains w | _ => false then (toks, none)
  else mlirBlock toks.length false [] toks

end MojoGrimoire.Parse
