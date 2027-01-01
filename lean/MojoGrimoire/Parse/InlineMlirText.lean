import MojoGrimoire.Parse.Lexer

/-!
The texts of inline MLIR (#2505): the constants, the types and the operations that a program
writes between backticks as MLIR prints them.

A text that holds a whole constant is that constant, whatever follows it. A type has nothing
after it but blanks and a comment, and no blank before it. Each reader here gives what it
reads and the characters after that.
-/

namespace MojoGrimoire.Parse

/-- The text `cs` after its blanks and its comments, which run from `//` to the end of the line. -/
def mlirBlanks : Nat → List Char → List Char
  | 0, cs => cs
  | n + 1, cs => match cs with
    | '/' :: '/' :: rest => mlirBlanks n (rest.dropWhile (· != '\n'))
    | c :: rest => if c.isWhitespace then mlirBlanks n rest else cs
    | [] => []

@[inherit_doc mlirBlanks]
def afterBlanks (cs : List Char) : List Char := mlirBlanks (cs.length + 1) cs

/-- Whether `c` goes on the word of MLIR before it. -/
def goesOnMlirWord (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || c == '.'

/-- The word that `cs` starts with, and what follows it. -/
def mlirWord (cs : List Char) : String × List Char :=
  (String.ofList (cs.takeWhile goesOnMlirWord), cs.dropWhile goesOnMlirWord)

/-- Whether `w` is a type of integers of a fixed width: `i32`, `si8`, `ui64`. -/
def isMlirInteger (w : String) : Bool :=
  ["si", "ui", "i"].any fun k => (w.dropPrefix? k).any fun n => !n.isEmpty && n.toString.toList.all Char.isDigit && n.front != '0'

/-- The types of MLIR named by a word, beside `index` and those of integers. -/
def mlirTypeWords : List String :=
  ["none", "f16", "f32", "f64", "f80", "f128", "bf16", "tf32"]

/-- The words that start a type or a constant that the model does not read. -/
def mlirOutsideWords : List String :=
  ["vector", "tensor", "memref", "complex", "tuple", "dense", "dense_resource", "sparse", "array", "affine_map",
   "affine_set", "distinct", "strided", "loc", "opaque"]

/-- What a text of MLIR is: an index, a constant or a type of another kind, the constants
`{x = 5 : index}` by name, each with its value when it is an index, no text of MLIR, or one that the model
does not read. -/
inductive MlirText where
  | index (value : Option Int)
  | other
  | entries (values : List (String × Option Int))
  | malformed
  | outside
  deriving BEq

/-- The digits that `cs` starts with in the base `base`, as a number, and what follows. -/
def mlirDigits (base : Nat) (cs : List Char) : Nat × List Char :=
  let isDigit (c : Char) := if base == 16 then c.isHexDigit else c.isDigit
  ((cs.takeWhile isDigit).foldl (fun n d => base * n + digitValue d) 0, cs.dropWhile isDigit)

/-- Whether `cs` starts with the marks of a text that the model does not read. -/
def startsOutside (cs : List Char) : Bool := match cs with
  | '!' :: c :: _ => c.isAlpha
  | c :: _ => ['#', '[', '(', '@', '"', '<'].contains c
  | [] => false

/-- Reads the constant that `cs` starts with. A number with no type after it is one of 64 bits
and no index, and only an index is told from the others. It must fit its type, and minus zero is none. -/
def mlirConstant (cs : List Char) : MlirText × List Char :=
  let cs := afterBlanks cs
  let (negative, ds) := match cs with
    | '-' :: rest => (true, afterBlanks rest)
    | _ => (false, cs)
  if !ds.head?.any Char.isDigit then
    if negative then (.malformed, ds) else
    let (w, rest) := mlirWord cs
    if startsOutside cs || mlirOutsideWords.contains w then (.outside, rest)
    else if w == "index" || w == "true" || w == "false" || w == "unit" || mlirTypeWords.contains w || isMlirInteger w then
      (.other, rest)
    else (.malformed, rest)
  else
  let (n, rest) := match ds with
    | '0' :: 'x' :: d :: more => if d.isHexDigit then mlirDigits 16 (d :: more) else mlirDigits 10 ds
    | _ => mlirDigits 10 ds
  let value : Int := if negative then -n else n
  let fraction := match rest with
    | '.' :: more => some (more.dropWhile Char.isDigit)
    | _ => none
  match afterBlanks (fraction.getD rest) with
  | ':' :: type =>
    let (w, rest) := mlirWord (afterBlanks type)
    if fraction.isSome then (if w.startsWith "f" && mlirTypeWords.contains w then .other else .malformed, rest) else
    if startsOutside (afterBlanks type) || mlirOutsideWords.contains w then (.outside, rest) else
    let fits := -(2 ^ 63) ≤ value && value < 2 ^ 63 && !(negative && n == 0)
    if w == "index" && fits then (.index (some value), rest)
    else if isMlirInteger w && fits then (.other, rest)
    else (.malformed, rest)
  | after => (if negative && n == 0 then .malformed else .other, after)

/-- Reads the constants by name of `cs` after a `{`, up to the closing `}`. -/
def mlirEntries : Nat → List Char → List (String × Option Int) → MlirText × List Char
  | 0, cs, _ => (.outside, cs)
  | n + 1, cs, found =>
    match afterBlanks cs with
    | '}' :: rest => (.entries found.reverse, rest)
    | cs =>
      let (name, rest) := mlirWord cs
      match name.isEmpty, afterBlanks rest with
      | false, '=' :: rest =>
        let (value, rest) := mlirConstant rest
        match value, afterBlanks rest with
        | .malformed, _ => (.malformed, rest)
        | .outside, _ => (.outside, rest)
        | value, ',' :: rest => mlirEntries n rest ((name, indexOf value) :: found)
        | value, '}' :: rest => (.entries ((name, indexOf value) :: found).reverse, rest)
        | _, rest => (.malformed, rest)
      | _, rest => (.outside, rest)
where
  /-- The number of the index `t`. -/
  indexOf (t : MlirText) : Option Int := match t with
    | .index v => v
    | _ => none

/-- What the text `s` is as a constant. -/
def mlirAttribute (s : String) : MlirText :=
  match afterBlanks s.toList with
  | '{' :: rest => (mlirEntries (rest.length + 1) rest []).1
  | cs => (mlirConstant cs).1

/-- What the text `s` is as a type. -/
def mlirType (s : String) : MlirText :=
  let cs := s.toList
  let (w, rest) := mlirWord cs
  if startsOutside cs then (if w.isEmpty && !(cs.drop 1).any (fun c => c == '.' || c == '<') then .malformed else .outside)
  else if mlirOutsideWords.contains w then .outside
  else if !(afterBlanks rest).isEmpty then .malformed
  else if w == "index" then .index none
  else if mlirTypeWords.contains w || isMlirInteger w then .other
  else .malformed

/-- An operation of a text: its name, the constants between the braces after it, the names in its
`%{x}` that are operands, and what stands in those that are types. -/
structure MlirOperationText where
  name : String
  properties : List (String × Option Int) := []
  operands : List String := []
  types : List String := []
  deriving BEq

/-- Reads the operands of `cs`, each `%{x}`, separated by commas. -/
def mlirOperands : Nat → List Char → Option (List String × List Char)
  | 0, _ => none
  | n + 1, cs => match afterBlanks cs with
    | '%' :: '{' :: rest =>
      let x := rest.takeWhile (· != '}')
      let rest := afterBlanks (rest.drop (x.length + 1))
      match rest with
      | ',' :: more => do
        let (xs, rest) ← mlirOperands n more
        pure (String.ofList x :: xs, rest)
      | _ => some ([String.ofList x], rest)
    | _ => none

/-- Reads the type `index` or `%{…}`, and gives what stands in the braces, or nothing for `index`. -/
def mlirTypeOf (cs : List Char) : Option (String × List Char) := match afterBlanks cs with
  | '%' :: '{' :: rest =>
    let x := rest.takeWhile (· != '}')
    some (String.ofList x, rest.drop (x.length + 1))
  | cs => let (w, rest) := mlirWord cs; if w == "index" then some ("", rest) else none

/-- Reads types separated by commas, up to a `)` (`mlirTypeOf`). -/
def mlirTypeList : Nat → List Char → Option (List String × List Char)
  | 0, _ => none
  | n + 1, cs => do
    let (t, rest) ← mlirTypeOf cs
    match afterBlanks rest with
    | ',' :: more => do let (ts, rest) ← mlirTypeList n more; pure (t :: ts, rest)
    | ')' :: rest => pure ([t], rest)
    | _ => none

/-- What the text of an operation is that starts with a quote, the general form of MLIR:
`"index.add"(%{x}, %{y}) : (index, index) -> index`. -/
def generalOperation (cs : List Char) : Option MlirOperationText := do
  let name := cs.takeWhile (· != '"')
  let '(' :: rest := afterBlanks (cs.drop (name.length + 1)) | none
  let (operands, rest) ← match afterBlanks rest with
    | ')' :: _ => some ([], afterBlanks rest)
    | _ => mlirOperands (rest.length + 1) rest
  let ')' :: rest := afterBlanks rest | none
  let (properties, rest) ← match afterBlanks rest with
    | '<' :: '{' :: rest => match mlirEntries (rest.length + 1) rest [] with
      | (.entries es, '>' :: rest) => some (es, rest)
      | _ => none
    | rest => some ([], rest)
  let ':' :: rest := afterBlanks rest | none
  let '(' :: rest := afterBlanks rest | none
  let (types, rest) ← match afterBlanks rest with
    | ')' :: rest => some ([], rest)
    | _ => mlirTypeList (rest.length + 1) rest
  let '-' :: '>' :: rest := afterBlanks rest | none
  let (result, rest) ← mlirTypeOf rest
  guard (types.length == operands.length && (afterBlanks rest).isEmpty)
  pure { name := String.ofList name, properties, operands, types := (types ++ [result]).filter (!·.isEmpty) }

/-- What the text `cs` is as an operation, as MLIR prints it: a name and its operands, with
constants by name in braces after them, or the number of an `index.constant`. -/
def mlirOperation (cs : List Char) : Option MlirOperationText := do
  let cs := afterBlanks cs
  if let '"' :: rest := cs then return ← generalOperation rest
  let (name, rest) := mlirWord cs
  let rest := afterBlanks rest
  let afterOperands (o : MlirOperationText) (rest : List Char) : Option MlirOperationText :=
    match afterBlanks rest with
    | [] => some o
    | '{' :: rest => match mlirEntries (rest.length + 1) rest [] with
      | (.entries _, rest) => if (afterBlanks rest).isEmpty then some o else none
      | _ => none
    | _ => none
  match rest with
  | '%' :: _ => do
    let (operands, rest) ← mlirOperands (rest.length + 1) rest
    afterOperands { name, operands } rest
  | _ =>
    if name != "index.constant" then afterOperands { name } rest else
    let (value, rest) := numberAlone rest
    match value with
    | some v =>
      -- The type may follow the number, as it does where a constant is put into the text.
      let rest := match afterBlanks rest with
        | ':' :: type => if (mlirWord (afterBlanks type)).1 == "index" then (mlirWord (afterBlanks type)).2 else rest
        | _ => rest
      afterOperands { name, properties := [("value", some v)] } rest
    | none => none
where
  /-- The number that `cs` starts with. -/
  numberAlone (cs : List Char) : Option Int × List Char :=
    let digits := (String.ofList (cs.takeWhile fun c => c == '-' || c.isHexDigit || c == 'x'))
    match mlirAttribute (digits ++ " : index") with
    | .index v => (v, cs.drop digits.length)
    | _ => (none, cs)

end MojoGrimoire.Parse
