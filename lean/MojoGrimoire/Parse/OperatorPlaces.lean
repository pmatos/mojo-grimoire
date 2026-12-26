import MojoGrimoire.Check.OperatorNames
import MojoGrimoire.Parse.CallPlaces
import MojoGrimoire.Parse.Layout

/-!
The places of the operators whose methods ask for them, `call_location()` (#2079).

An operator calls a method of a struct, and the place of that call is the one of the
operator itself. The method that the operator calls takes no arguments for it. So the
struct has a second method here, a copy of the first with another name
(`placedMethod`), which `callerPlaces` gives the line and the column as it does to
any function. The first operand of the operator holds the two numbers, in a call
of a function that gives the operand back (`operandFunction`). Once the operator is known to
call the first method, the call becomes one of the second
(`MojoGrimoire.Parse.placedOperator`).

The first method is not always inlined any more, so what still calls it has no place that a
program can read: a call that the program writes, a comparison in a chain after the first
one, and an operand `x^`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The function that gives its first argument back, with the line and the column of
the operator after it. -/
def operandFunction : Name := "_operand"

/-- The declaration of `operandFunction`. -/
def operandSource : String := s!"
def {operandFunction}[T: AnyType, //](ref x: T, _line: Int, _column: Int) -> ref [x] T:
    return x
"

/-- The copy of the method `m` of an operator that takes the place of the operator. The name
starts as those of the methods that the language calls: `__placed__add` for `__add__`. An
overloaded method keeps its index. -/
def placedMethod (m : Name) : Name :=
  overloadName ("__placed" ++ ((baseName m).dropEnd 2).toString) ((overloadIndex m).getD 0)

/-- The level of `**`, which binds closer than a sign before its left operand. -/
def powerLevel : Nat := 7

/-- The operators with two operands that call methods, by their level: the higher the
level, the closer the operator binds. -/
def leveledOperators : List (String × BinOp × Nat) :=
  [("<", .lt, 0), ("<=", .le, 0), (">", .gt, 0), (">=", .ge, 0), ("==", .eq, 0), ("!=", .ne, 0),
   ("|", .bitOr, 1), ("^", .bitXor, 2), ("&", .bitAnd, 3), ("<<", .shiftLeft, 4), (">>", .shiftRight, 4),
   ("+", .add, 5), ("-", .sub, 5), ("*", .mul, 6), ("@", .matMul, 6), ("/", .div, 6), ("//", .floorDiv, 6),
   ("%", .mod, 6), ("**", .pow, powerLevel)]

/-- The columns, from 1 and counted in bytes, of each symbol `s` of the line that stands in
no text and no comment. -/
def symbolColumns (s : String) (line : String) : List Nat :=
  let rec go (fuel : Nat) (quote : Option Char) (column : Nat) (cs : List Char) : List Nat :=
    match fuel, cs with
    | 0, _ | _, [] => []
    | fuel + 1, c :: rest => match quote with
      | some q => if c == '\\' then go fuel quote (column + 1 + ((rest.head?.map (·.utf8Size)).getD 0)) (rest.drop 1) else
        go fuel (if c == q then none else quote) (column + c.utf8Size) rest
      | none =>
        if c == '#' then [] else
        if c == '"' || c == '\'' then go fuel (some c) (column + 1) rest else
        match symbols.find? fun t => t.toList.isPrefixOf cs with
        | some t =>
          let after := go fuel none (column + t.length) (cs.drop t.length)
          if t == s then column :: after else after
        | none => go fuel none (column + c.utf8Size) rest
  go line.length none 1 line.toList

/-- How many of the tokens `ts`, which start with a `def`, belong to that function. -/
def functionLength (ts : List Tok) : Nat :=
  let rec block (depth n : Nat) : List Tok → Nat
    | [] => n
    | .indent _ :: ts => block (depth + 1) (n + 1) ts
    | .dedent :: ts => if depth ≤ 1 then n + 1 else block (depth - 1) (n + 1) ts
    | _ :: ts => block depth (n + 1) ts
  let rec header (depth n : Nat) : List Tok → Nat
    | [] => n
    | .sym ":" :: .newline :: ts => if depth == 0 then block 0 (n + 2) ts else header depth (n + 2) ts
    | .newline :: ts => if depth == 0 then n + 1 else header depth (n + 1) ts
    | t :: ts =>
      let depth := if [.sym "(", .sym "[", .sym "{"].contains t then depth + 1
        else if [.sym ")", .sym "]", .sym "}"].contains t then depth - 1 else depth
      header depth (n + 1) ts
  header 0 0 ts

/-- The method with the tokens `toks`, from its `def`, under the name `m`, with two parameters
more after its own, the line and the column that it answers `call_location()` with. -/
def placedCopy (m : Name) (toks : List Token) : List Token :=
  let own := callerParameters 1
  let commas (tss : List (List Tok)) : List Tok := [Tok.sym ","].intercalate tss
  let rec params (depth : Nat) (before : Tok) : List Token → List Token
    | [] => []
    | t :: ts =>
      let shown (ts : List Tok) : List Token := ts.map (⟨·, t.line⟩)
      if t.tok == .sym ")" && depth == 1 then
        shown ((if before == .sym "," then [] else [.sym ","]) ++ commas (own.map fun x => [.ident x, .sym ":", .ident "Int"])) ++ t :: body ts
      else
        let depth := if [.sym "(", .sym "[", .sym "{"].contains t.tok then depth + 1
          else if [.sym ")", .sym "]", .sym "}"].contains t.tok then depth - 1 else depth
        t :: params depth t.tok ts
  match toks with
  | d :: x :: ts => d :: { x with tok := .ident m } :: params 0 d.tok ts
  | ts => ts
where
  /-- The tokens of the body, with the answers. -/
  body : List Token → List Token
    | [] => []
    | f :: o :: ts =>
      if f.tok == .ident callerFunction && o.tok == .sym "(" then
        { f with tok := .ident placeFunction } :: o ::
          ([.sym ","].intercalate ((callerParameters 1).map fun x => [Tok.ident x])).map (⟨·, f.line⟩) ++ body ts
      else f :: body (o :: ts)
    | [t] => [t]

/-- How many of the tokens `ts` belong to an operand of an operator of the level `level`:
those before the operator, the last one first, when `back` holds, and otherwise those after
it. The operand ends at a looser operator, and after its operator at one as loose. -/
def operandLength (level : Nat) (back : Bool) (ts : List Tok) : Nat :=
  let opening := if back then [")", "]", "}"] else ["(", "[", "{"]
  let closing := if back then ["(", "[", "{"] else [")", "]", "}"]
  let rec go (depth n : Nat) : List Tok → Nat
    | [] => n
    | t :: ts =>
      let on (depth : Nat) := go depth (n + 1) ts
      match t with
      | .newline | .indent _ | .dedent => if depth == 0 then n else on depth
      | .ident _ => if depth == 0 && !endsOperand t then n else on depth
      | .sym s =>
        if opening.contains s then on (depth + 1)
        else if closing.contains s then if depth == 0 then n else on (depth - 1)
        else if depth != 0 || s == "." then on depth
        else match leveledOperators.lookup s with
          | some (_, l) =>
            -- A sign belongs to its operand, which only a power ends before.
            let sign := if back then !(ts.head?.any endsOperand) else n == 0
            if sign then if level == powerLevel && back then n else on depth
            else if back then if l < level || level == powerLevel || l == 0 then n else on depth
            else if l ≤ level then n else on depth
          | none => if s == "~" && level != powerLevel then on depth else n
      | _ => on depth
  go 0 0 ts

/-- The tokens `toks` of the text `source` where each operator whose method asks for the
place of its call has it, if the file imports `call_location`. -/
def operatorPlaces (source : String) (toks : List Token) : List Token := Option.getD (dflt := toks) do
  guard (toks.any (·.tok == .ident callerFunction))
  let all := (toks.map (·.tok)).toArray
  let at_ (i : Nat) : Tok := all.getD i .newline
  let size := all.size
  let stands := (standings all.toList).toArray
  -- With brackets the question is another one.
  guard (!(all.toList.zip (all.toList.drop 1)).contains (.ident callerFunction, .sym "["))
  let methods := leveledOperators.flatMap fun (_, op, _) => [Check.binaryMethod op, Check.reflectedMethod op]
  let nameAt (d : Nat) : Name := match at_ (d + 1) with
    | .ident x => x
    | _ => ""
  let defs := (List.range size).filter fun i => at_ i == .ident "def" && methods.contains (nameAt i)
  let asking := (defs.filter fun d => alwaysInlined (decoratorLines all d) && (List.range size).any fun i =>
    at_ i == .ident callerFunction && (stands.getD i {}).owner == some d).map nameAt
  guard (!asking.isEmpty)
  -- Each method of such a name, from its first decorator to its end, is there twice.
  let copied := (defs.filter fun d => asking.contains (nameAt d)).map fun d =>
    (d, d - ((decoratorLines all d).map (·.length + 1)).sum, d + functionLength (all.extract d size).toList)
  let copies (i : Nat) : List Token := (copied.find? fun (_, start, _) => start == i).elim [] fun (d, start, stop) =>
    ((toks.drop start).take (d - start)) ++ placedCopy (placedMethod (nameAt d)) ((toks.drop d).take (stop - d))
  let undecorated (i : Nat) : Bool := copied.any fun (d, start, _) => start ≤ i && i < d
  let lines := (source.splitOn "\n").toArray
  let columnOf (i : Nat) (s : String) : Option Nat := do
    let line := (toks[i]?).elim 0 (·.line)
    let same := (List.range size).filter fun k => at_ k == .sym s && (toks[k]?).any (·.line == line)
    let columns := symbolColumns s (lines.getD (line - 1) "")
    guard (columns.length == same.length)
    columns[same.idxOf i]?
  -- Where each operand that holds a place starts and ends, with the place.
  let operands ← ((List.range size).filter fun i => i != 0 && endsOperand (at_ (i - 1)) && !(stands.getD i {}).placeless).filterMapM fun i => do
    let .sym s := at_ i | pure none
    let some (op, level) := leveledOperators.lookup s | pure none
    unless asking.contains (Check.binaryMethod op) || asking.contains (Check.reflectedMethod op) do return none
    let left := operandLength level true (all.extract 0 i).toList.reverse
    let literal := left == 1 && !(at_ (i - 1) matches .ident _)
    let right := operandLength level false (all.extract (i + 1) size).toList
    let (start, stop) := if literal then (i + 1, i + 1 + right) else (i - left, i)
    -- A comparison after another one in a chain, and an operand that moves.
    let chained := level == 0 && left < i && match at_ (i - left - 1) with
      | .sym s => (leveledOperators.lookup s).any (·.2 == 0)
      | t => [.ident "in", .ident "is"].contains t
    if chained || start == stop || at_ (stop - 1) == .sym "^" then return none
    let column ← columnOf i s
    pure (some (start, stop, (toks[i]?).elim 0 (·.line), column))
  let shown (line : Nat) (ts : List Tok) : List Token := ts.map (⟨·, line⟩)
  let written := toks.zipIdx.flatMap fun (t, i) =>
    let closes := (operands.filter (·.2.1 == i)).flatMap fun (_, _, line, column) =>
      shown line [.sym ",", .int line, .sym ",", .int column, .sym ")"]
    let opens := (operands.filter (·.1 == i)).flatMap fun _ => shown t.line [.ident operandFunction, .sym "("]
    copies i ++ closes ++ opens ++ if undecorated i then [] else [t]
  -- The last token ends the file.
  pure (written.dropLast ++ layout (operandSource.toList.count '\n' + 1) (lexLines operandSource).tokens)

end MojoGrimoire.Parse
