import MojoGrimoire.Parse.Brackets
import MojoGrimoire.Parse.Monad

/-!
The calls of `vectorize` of `std.algorithm` (#2054).

`vectorize[W](n, f)` calls a function for groups of `W` indices. The type of
that function has brackets of its own, for the width of a group, which no type
of the subset has. So a call stands here for the loops that it runs, which
name the function themselves. The function is only read, and what it captured
lives until the last loop ends, as with the call.
-/

namespace MojoGrimoire.Parse

/-- The parts of the tokens `ts` between the commas that no bracket holds. -/
def argumentParts (ts : List Tok) : List (List Tok) :=
  let step (acc : Nat × List Tok × List (List Tok)) (t : Tok) : Nat × List Tok × List (List Tok) :=
    let (depth, part, parts) := acc
    if t == .sym "," && depth == 0 then (0, [], part.reverse :: parts) else
    let depth := if [.sym "(", .sym "[", .sym "{"].contains t then depth + 1
      else if [.sym ")", .sym "]", .sym "}"].contains t then depth - 1 else depth
    (depth, t :: part, parts)
  let (_, part, parts) := ts.foldl step (0, [], [])
  (if part.isEmpty then parts else part.reverse :: parts).reverse

/-- An argument and the name that it is given by, if it is. -/
def partName : List Tok → Option String × List Tok
  | .ident x :: .sym "=" :: e => (some x, e)
  | e => (none, e)

/-- The number of arguments, one or two, of the function whose header goes on with the
tokens `ts` after its name, if it has one parameter in brackets, all of these are of the
type `Int`, and it neither raises nor gives a result. -/
def headerArity (ts : List Token) : Option Nat := do
  let number (p : List Tok) : Bool := p matches [.ident _, .sym ":", .ident "Int"]
  let (width, rest) ← closedBrackets 0 ts
  let (args, rest) ← closedBrackets 0 rest
  let widths := argumentParts (width.drop 1).dropLast
  let args := argumentParts (args.drop 1).dropLast
  let effects := (rest.takeWhile (·.tok != .newline)).map (·.tok) |>.takeWhile (· != .sym ":")
  guard (widths.length == 1 && widths.all number && args.all number && !effects.contains (.ident "raises"))
  guard (!effects.contains (.sym "->") || effects.getLast? == some (.ident "None"))
  guard (args.length == 1 || args.length == 2)
  pure args.length

/-- The same of the function `f` of the file `toks`: the last one of its name before the
line `line`. -/
def groupArity (toks : List Token) (f : String) (line : Nat) : Option Nat :=
  let rec go (last : Option Nat) : List Token → Option Nat
    | ⟨.ident "def", l⟩ :: ⟨.ident g, _⟩ :: ts =>
      if g == f && l ≤ line && ts.head?.any (·.tok == .sym "[") then go (headerArity ts) ts else go last ts
    | _ :: ts => go last ts
    | [] => last
  go none toks

/-- Whether no form of `vectorize` takes the brackets `params` and the
arguments `args`, on the line `line` of the file `toks`: there is no width or
more than one, a name is unknown, a variable stands in the brackets, the function is
a value that a variable holds or that a call makes, or a function of the file stands for
the size or does not fit (`groupArity`). -/
def misfitsVectorize (toks : List Token) (line : Nat) (params args : List (Option String × List Tok)) : Bool :=
  let declared (f : String) := (toks.zip (toks.drop 1)).any fun (a, b) => a.tok == .ident "def" && b.tok == .ident f
  let isVar (t : Tok) : Bool := (toks.zip (toks.drop 1)).any fun (a, b) =>
    a.tok == .ident "var" && b.tok == t && b.line < line
  let fixed := (params.lookup (some "size")).isSome
  let unfit (i : Nat) (x : Option String) (e : List Tok) : Bool := match e with
    | [.ident f] | [.ident f, .sym "^"] => declared f && match groupArity toks f line with
      | some n => (n == 2 && fixed) || (i == 0 && x.isNone && !fixed)
      | none => true
    | .ident "lambda" :: ts => match headerArity (ts.map (⟨·, line⟩)) with
      | some n => n == 2 && fixed
      | none => true
    | _ => false
  let made (e : List Tok) : Bool := match e with
    | [.ident _] => e.any isVar
    | .ident f :: .sym "(" :: _ => f != "lambda"
    | _ => false
  let last := (args.lookup (some "closure")) <|> (args.getLast?.bind fun (x, e) => if x.isNone then some e else none)
  !params.head?.any (·.1.isNone) || (params.drop 1).any (·.1.isNone) ||
    params.any (·.1.any (!["unroll_factor", "size"].contains ·)) || params.any (·.2.any isVar) ||
    last.any made ||
    args.any (·.1.any (!["size", "closure"].contains ·)) || args.zipIdx.any fun ((x, e), i) => unfit i x e

/-- The lines that a call of `vectorize` with the brackets `params` and the
arguments `args` stands for, the `k`th of the file `toks`, on its line `line`.
With the size in the brackets, a rest that is a power of two is one group. A
size below zero is rounded down as an unsigned number. -/
def vectorizeLines (toks : List Token) (line k : Nat) (params args : List Tok) : Option (List String) := do
  let text := spell none
  let params := (argumentParts params).map partName
  let args := (argumentParts args).map partName
  -- No form of `String` has this name either.
  if misfitsVectorize toks line params args then return ["_ = String(vectorize=0)"]
  let (none, width) ← params.head? | none
  guard (params.tail.all fun (x, _) => x == some "unroll_factor" || x == some "size")
  let fixed := params.lookup (some "size")
  let w := s!"({text width})"
  let u := s!"({(params.lookup (some "unroll_factor")).elim "1" text})"
  let order := if fixed.isSome then ["closure"] else ["size", "closure"]
  guard (args.length == order.length)
  let given (x : String) : Option (List Tok) := args.lookup (some x) <|> do
    let (none, e) ← args[← order.idxOf? x]? | none
    pure e
  let name (x : String) := s!"_vectorize_{x}{k}"
  -- A `lambda` is a function with a name of its own here.
  let (f, arity, written) ← match ← given "closure" with
    | [.ident f] | [.ident f, .sym "^"] => (groupArity toks f line).map ((f, ·, []))
    | .ident "lambda" :: ts => do
      let (brackets, rest) ← closedBrackets 0 (ts.map (⟨·, line⟩))
      let (args, rest) ← closedBrackets 0 rest
      let rest := rest.map (·.tok)
      let captures := if rest.head? == some (.sym "{") then "" else " {imm}"
      let effects := rest.takeWhile (· != .sym ":")
      let body := rest.drop (effects.length + 1)
      let f := name "function"
      pure (f, ← headerArity (ts.map (⟨·, line⟩)),
        [s!"def {f}{text brackets}{text args}{captures} {text effects}: return {text body}"])
    | _ => none
  let (n, all, whole, i) := (name "size", name "all", name "whole", name "index")
  let down (n by_ : String) := s!"({n} - Int(UInt({n}) % UInt({by_})))"
  let positive := [s!"comptime assert {w} > 0", s!"comptime assert {u} > 0"]
  match fixed with
  | some size =>
    guard (arity == 1)
    let size := s!"({text size})"
    let rest := s!"({size} - {down size w})"
    let one := s!"({rest} > 0 and ({rest} & ({rest} - 1)) == 0)"
    pure (written ++ positive ++ [s!"comptime assert {size} >= 0",
      s!"for {i} in range(0, {down size w}, {w}): {f}[{w}]({i})",
      s!"comptime if {one}: {f}[{rest}]({down size w})",
      s!"for {i} in range({size} if {one} else {down size w}, {size}): {f}[1]({i})"])
  | none =>
    let more := if arity == 2 then s!", {w}" else ""
    let groups (a b : String) := s!"for {i} in range({a}, {b}, {w}): {f}[{w}]({i}{more})"
    -- For a size of zero or more, unrolling changes no call.
    let full := if (params.lookup (some "unroll_factor")).isNone then [groups "0" whole]
      else [s!"var {all} = {down n s!"{w} * {u}"}", groups "0" all, groups all whole]
    -- `max` with an `Int` takes a number of no other type, as `vectorize` does.
    pure (written ++ s!"var {n}: Int = max(Int.MIN, {text (← given "size")})" :: positive ++ s!"var {whole} = {down n w}" :: full ++
      [if arity == 2 then s!"if {whole} < {n}: {f}[{w}]({whole}, {n} - {whole})"
       else s!"for {i} in range({whole}, {n}): {f}[1]({i})"])

/-- The tokens of the loops that a call of `vectorize` stands for, the `k`th
of the file `toks`, and those after it. `ts` are the tokens that follow the
name, on the line `line`. -/
def vectorizeCall (toks : List Token) (line k : Nat) (ts : List Token) : Option (List Token × List Token) := do
  guard (ts.head?.any fun (t : Token) => t.tok == .sym "[")
  let (params, rest) ← closedBrackets 0 ts
  guard (rest.head?.any fun (t : Token) => t.tok == .sym "(")
  let (args, rest) ← closedBrackets 0 rest
  guard (rest.head?.all fun (t : Token) => t.tok == .newline || t.tok == .sym ";")
  let rest := match rest with
    | ⟨.sym ";", l⟩ :: rest => ⟨.newline, l⟩ :: rest
    | rest => rest
  let lines ← vectorizeLines toks line k (params.drop 1).dropLast (args.drop 1).dropLast
  let read (l : String) : List Token := (lexLines l).tokens.filterMap fun (t : Token) =>
    if t.tok matches .newline | .indent _ then none else some { t with line }
  pure ([Token.mk .newline line].intercalate (lines.map read), rest)

/-- The tokens `ts` of the file `toks`, from the `k`th call of `vectorize`
on, with the loops that each stands for. A call is a statement of its own, where
`start` holds, also with `_ = ` before it, since it gives `None`. After `;` it stands on a line of its own, and after
the `:` of a compound statement in a block of its own. `fuel` bounds the number of tokens. -/
def withoutVectorize (toks : List Token) : Bool → Nat → Nat → List Token → Except SyntaxError (List Token)
  | _, _, 0, ts => pure ts
  | _, _, _, [] => pure []
  | start, k, fuel + 1, t :: ts => do
    if t.tok == .ident "from" && start then
      let line := ts.takeWhile (·.tok != .newline)
      return t :: line ++ (← withoutVectorize toks false k fuel (ts.drop line.length))
    if t.tok == .ident "_" && start && (ts.take 2).map (·.tok) == [.sym "=", .ident "vectorize"] then
      return ← withoutVectorize toks true k fuel (ts.drop 1)
    if [.sym ";", .sym ":"].contains t.tok && ts.head?.any (·.tok == .ident "vectorize") then
      if t.tok == .sym ";" then return ⟨.newline, t.line⟩ :: (← withoutVectorize toks true k fuel ts)
      let line := ts.takeWhile (·.tok != .newline)
      return t :: ⟨.newline, t.line⟩ :: ⟨.indent (toks.length + 1), t.line⟩ :: (← withoutVectorize toks true k fuel line) ++
        ⟨.newline, t.line⟩ :: ⟨.dedent, t.line⟩ :: (← withoutVectorize toks true (k + line.length) fuel (ts.drop (line.length + 1)))
    if t.tok != .ident "vectorize" then
      return t :: (← withoutVectorize toks (t.tok matches .newline | .indent _ | .dedent) k fuel ts)
    let some (loops, rest) := if start then vectorizeCall toks t.line k ts else none
      | throw ⟨t.line, "outside the subset: this use of `vectorize`"⟩
    return loops ++ (← withoutVectorize toks false (k + 1) fuel rest)

/-- The tokens `toks` of a file with the names `imports`, with the loops that
each call of `vectorize` stands for. -/
def vectorizeTokens (imports : List String) (toks : List Token) : Except SyntaxError (List Token) :=
  if imports.contains "vectorize" then withoutVectorize toks true 0 toks.length toks else pure toks

end MojoGrimoire.Parse
