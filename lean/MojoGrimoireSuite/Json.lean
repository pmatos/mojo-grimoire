/-!
A reader of JSON for the `.cases.json` files of `tests/`.

Lean has one, `Lean.Json`, but the executable `mojo-grimoire` runs this
code, and one module of Lean's own libraries links all of them into it: it
then takes 55 ms to start instead of 10, and CI starts it 30,000 times per
run. `MojoGrimoireTest.Suite.Json` checks that the two readers agree.
-/

namespace MojoGrimoireSuite

/-- A JSON value. A number keeps its text, which nothing here reads. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (text : String)
  | str (s : String)
  | arr (items : Array Json)
  | obj (members : Array (String × Json))

namespace Json

/-- A token: a mark such as `{`, a string, or a bare word, which is a
number, `true`, `false` or `null`. -/
inductive Token where
  | mark (c : Char)
  | str (s : String)
  | word (s : String)
deriving BEq, Repr

/-- The character of four hexadecimal digits. Half a surrogate pair is not
one, so it is an error, as is anything but a digit. -/
def hex (digits : List Char) : Except String Char := do
  let n ← digits.foldlM (init := 0) fun n c =>
    if c.isDigit then pure (n * 16 + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then pure (n * 16 + (c.toNat - 'a'.toNat + 10))
    else if 'A' ≤ c && c ≤ 'F' then pure (n * 16 + (c.toNat - 'A'.toNat + 10))
    else throw s!"'{c}' is not a hexadecimal digit"
  if n.isValidChar then pure (Char.ofNat n) else throw s!"\\u escape {n} is not a character"

/-- What the lexer is inside of, with the text read so far. -/
inductive Inside where
  | nothing
  | string (soFar : String)
  | word (soFar : String)

/-- The tokens of `cs`, after those of `done`. -/
def tokens (inside : Inside) (done : Array Token) : List Char → Except String (Array Token)
  | [] => match inside with
    | .nothing => pure done
    | .word w => pure (done.push (.word w))
    | .string _ => throw "a string has no end"
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => match inside with
    | .string s => do tokens (.string (s.push (← hex [a, b, c, d]))) done rest
    | _ => throw "a \\ outside a string"
  | '\\' :: c :: rest => match inside with
    | .string s => do
      let e ← match c with
        | '"' | '\\' | '/' => pure c
        | 'n' => pure '\n'
        | 't' => pure '\t'
        | 'r' => pure '\r'
        | 'b' => pure '\x08'
        | 'f' => pure '\x0c'
        | _ => throw s!"'\\{c}' is not an escape"
      tokens (.string (s.push e)) done rest
    | _ => throw "a \\ outside a string"
  | c :: rest => match inside with
    | .string s =>
      if c == '"' then tokens .nothing (done.push (.str s)) rest
      else tokens (.string (s.push c)) done rest
    | _ =>
      let ended := match inside with
        | .word w => done.push (.word w)
        | _ => done
      if c == '"' then tokens (.string "") ended rest
      else if c.isWhitespace then tokens .nothing ended rest
      else if "{}[],:".contains c then tokens .nothing (ended.push (.mark c)) rest
      else match inside with
        | .word w => tokens (.word (w.push c)) done rest
        | _ => tokens (.word (String.singleton c)) done rest

/-- The value of a bare word. -/
def word (w : String) : Except String Json :=
  match w with
  | "null" => pure .null
  | "true" => pure (.bool true)
  | "false" => pure (.bool false)
  | _ =>
    if w.toList.all fun c => c.isDigit || "+-.eE".contains c then pure (.num w)
    else throw s!"{w} is not a value"

mutual

/-- The value that the tokens start with, and the tokens after it. The
first argument bounds the steps: the number of tokens is enough. -/
def value : Nat → List Token → Except String (Json × List Token)
  | 0, _ => throw "too many steps"
  | _ + 1, [] => throw "a value is missing"
  | _ + 1, .str s :: rest => pure (.str s, rest)
  | _ + 1, .word w :: rest => do pure (← word w, rest)
  | _ + 1, .mark '[' :: .mark ']' :: rest => pure (.arr #[], rest)
  | n + 1, .mark '[' :: rest => items n #[] rest
  | _ + 1, .mark '{' :: .mark '}' :: rest => pure (.obj #[], rest)
  | n + 1, .mark '{' :: rest => members n #[] rest
  | _ + 1, .mark c :: _ => throw s!"'{c}' starts no value"

/-- The rest of an array, after the items of `done`. -/
def items : Nat → Array Json → List Token → Except String (Json × List Token)
  | 0, _, _ => throw "too many steps"
  | n + 1, done, ts => do
    match ← value n ts with
    | (v, .mark ',' :: rest) => items n (done.push v) rest
    | (v, .mark ']' :: rest) => pure (.arr (done.push v), rest)
    | _ => throw "an array has no end"

/-- The rest of an object, after the members of `done`. -/
def members : Nat → Array (String × Json) → List Token → Except String (Json × List Token)
  | 0, _, _ => throw "too many steps"
  | n + 1, done, .str k :: .mark ':' :: ts => do
    match ← value n ts with
    | (v, .mark ',' :: rest) => members n (done.push (k, v)) rest
    | (v, .mark '}' :: rest) => pure (.obj (done.push (k, v)), rest)
    | _ => throw "an object has no end"
  | _ + 1, _, _ => throw "an object's member has no name"

end

/-- The one value that `text` holds. -/
def parse (text : String) : Except String Json := do
  let ts ← tokens .nothing #[] text.toList
  match ← value (ts.size + 1) ts.toList with
  | (v, []) => pure v
  | _ => throw "there is text after the value"

/-- The member `key` of an object. -/
def get (j : Json) (key : String) : Except String Json :=
  match j with
  | .obj ms => match ms.find? (·.1 == key) with
    | some (_, v) => pure v
    | none => throw s!"there is no member {key}"
  | _ => throw s!"not an object, so it has no member {key}"

/-- The names and values of an object, in order. -/
def entries : Json → Except String (Array (String × Json))
  | .obj ms => pure ms
  | _ => throw "not an object"

/-- The text of a string. -/
def text : Json → Except String String
  | .str s => pure s
  | _ => throw "not a string"

/-- The items of an array. -/
def array : Json → Except String (Array Json)
  | .arr a => pure a
  | _ => throw "not an array"

end Json
end MojoGrimoireSuite
