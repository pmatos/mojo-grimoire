import MojoGrimoire.Parse.ModuleUses

/-!
The statements of a declaration, in a program of several files (#1817):
which names each one binds, for which block, while `renameUses` renames what
the rest of it uses. An import in a function becomes `pass`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The block `b` with the names `xs`, which hide those of the file. -/
def Block.bind (b : Block) (xs : List Name) : Block :=
  { b with names := xs.reverse.map (·, .hidden) ++ b.names }

/-- The block `b` of a type as its members see it. They write a parameter of the
type after `Self.`, so that its name alone is nothing, also where the prelude
has one. -/
def Block.asBody (b : Block) (mark : String) : Block :=
  { b with names := b.names.map fun (x, n) => (x, if inPrelude x then .own (redeclaredName mark x) else n) }

/-- Whether the name `x` is in the block `b` a parameter in brackets, or
another thing with a name of its own (`redeclaredName`). -/
def Block.hasOwn (b : Block) (x : Name) : Bool :=
  b.names.any fun (y, n) => y == x && (n matches .parameter | .own _)

/-- Whether a declaration of `x` right in the block `b` repeats a parameter in
brackets: of the function whose body `b` is, or of the type that this is a
member of, whose block is then the first of `bs`. -/
def Block.repeatsParameter (b : Block) (bs : List Block) (x : Name) : Bool :=
  b.hasOwn x || (bs.head?.any fun outer => outer.type && !outer.extension && outer.hasOwn x)

/-- The tokens of `_ = x`, at the line `line`. -/
def useOf (line : Nat) (x : Name) : List Token :=
  [.ident "_", .sym "=", .ident x].map (⟨·, line⟩)

/-- Which parameters a list holds: those in the parentheses of a function, or
those in the brackets of a function, or of a type or a constant. -/
inductive ParamList where
  | arguments
  | function
  | type
  deriving BEq

/-- The tokens `ts` between the brackets of a list of parameters, renamed,
and the block `b` with the parameters. Each one is in scope for the types of
those after it. One in the brackets of a function that is named like something
of the prelude gets a name of its own. -/
def renameParams (bs : List Block) (b : Block) (kind : ParamList) (ts : List Token) :
    Walk (List Token × Block) := do
  let mark := (← get).mark
  let mut b := b
  let mut out : List (List Token) := []
  for p in splitParts (.sym ",") ts.length ts do
    let mut start : List Token := []
    let mut rest := p
    for _ in p do
      match rest with
      | t :: more =>
        let next := more.head?.map (·.tok)
        match t.tok, next with
        | .sym "*", _ | .sym "**", _ | .sym "/", _ => start := start ++ [t]; rest := more
        | .ident x, some (.ident _) =>
          if conventionWords.contains x then start := start ++ [t]; rest := more else break
        | .ident "ref", some (.sym "[") =>
          let (origin, after) := splitGroup (more.drop 1)
          start := start ++ [t] ++ more.take 1 ++ (← renameUses (b :: bs) origin) ++ after.take 1
          rest := after.drop 1
        | _, _ => break
      | [] => break
    match rest with
    | ⟨.ident x, l⟩ :: more =>
      let own := kind == .function && inPrelude x && !expressionWords.contains x
      out := out ++ [start ++ [⟨.ident (if own then redeclaredName mark x else x), l⟩] ++ (← renameUses (b :: bs) more)]
      let binding : LocalBinding := if own then .own (redeclaredName mark x) else if kind == .arguments then .hidden else .parameter
      b := { b with names := (x, binding) :: b.names }
    | _ => out := out ++ [start ++ (← renameUses (b :: bs) rest)]
  let commas := (splitCommas ts.length ts)
  return (weave out commas, b)
where
  /-- The commas between the parts of `ts`. -/
  splitCommas : Nat → List Token → List Token
    | 0, _ => []
    | n + 1, ts => match (splitOutside (· == .sym ",") 0 [] ts).2 with
      | c :: rest => c :: splitCommas n rest
      | [] => []
  /-- The parts `ps` with the tokens `cs` between them. -/
  weave : List (List Token) → List Token → List Token
    | p :: ps, c :: cs => p ++ c :: weave ps cs
    | ps, _ => ps.flatten

/-- The header of a function or a struct after its name, up to its `:`: its
lists of parameters, in brackets and for a function in parentheses, and what
follows them. The parameters go to the block `b` of its body. -/
def renameHeader (bs : List Block) (b : Block) (function : Bool) (ts : List Token) : Walk (List Token × Block) := do
  let mut b := b
  let mut out : List Token := []
  let mut rest := ts
  for opening in if function then ["[", "("] else ["["] do
    if let t :: more := rest then
      if t.tok == .sym opening then
        let (group, after) := splitGroup more
        let (group, b') ← renameParams bs b (if opening == "(" then .arguments else if function then .function else .type) group
        b := b'
        out := out ++ [t] ++ group ++ after.take 1
        rest := after.drop 1
  -- The word after the parameters is no name, though a file may give it to one.
  if let ⟨.ident "raises", l⟩ :: more := rest then
    if function then return (out ++ ⟨.ident "raises", l⟩ :: (← renameUses (b :: bs) more), b)
  return (out ++ (← renameUses (b :: bs) rest), b)

/-- Whether an import may stand in the block `b`. -/
def importError (file : List Name) (line : Nat) : LinkError :=
  ⟨file, line, .invalidImport, "'import' statements must be at module or function scope"⟩

/-- What an import in the innermost of the blocks `bs` becomes, and that
block with the names it binds. -/
def renameImport (b : Block) (bs : List Block) (ts : List Token) : Walk (List Token × Block) := do
  let r ← read
  let file := r.found.file
  let line := (ts.head?.map (·.line)).getD 0
  let instead (e : LinkError) : Walk (List Token) := return useOf line (← reportName e)
  unless b.imports do
    let e ← reportName (importError file line)
    if b.type then
      let head := [Tok.ident "def", .ident e, .sym "(", .ident "self", .sym ")", .sym ":"].map (⟨·, line⟩)
      return (head ++ useOf line e, b)
    return (useOf line e, b)
  let form ← match readImport ts with
    | .ok form => pure form
    | .error e =>
      -- An import that is not complete has its error at the end of its line.
      let last := (← get).lineEnd
      return (← instead ⟨file, if e.line == 0 then last else e.line, .syntax, e.message⟩, b)
  let new : List (Name × LocalBinding) := match form with
    | .modules ms => ms.map fun (m, k) => (k.getD (m.parts.headD ""), .module m k.isSome line)
    | .names m ns => ns.map fun (n, k) => (k.getD n, .name m n line)
    | .star _ => []
  let mut b := b
  if let .star m := form then
    b := { b with stars := (m, line) :: b.stars }
    modify fun s => { s with localStars := (r.number, line, m) :: s.localStars }
  let mut out : List Token := [⟨.ident "pass", line⟩]
  for (x, n) in new do
    let clash := b.names.any fun (y, old) => y == x && match old, n with
      | .module _ false _, .module _ false _ | .name .., .name .. => false
      | _, _ => true
    if clash then out ← instead ⟨file, line, .duplicate, s!"invalid redefinition of '{x}'"⟩
    else b := { b with names := (x, n) :: b.names }
  -- An unknown module is an error even when nothing uses it.
  if let .modules ms := form then
    if r.number != 0 then
      for (m, _) in ms do
        if let .error e ← attempt (locate linkFuel file line m) then out ← instead e
  -- The main file's own imports are checked even when nothing uses them, but
  -- for the names that one in a `comptime if` or `for` takes.
  if r.number == 0 then
    let late (e : LinkError) : Walk Unit := do
      let _ ← reportName e
      modify fun s => { s with late := s.late ++ ((s.errors.findIdx? (· == e)).toList) }
    for (x, n) in if b.compileTime && !(form matches .modules _) then [] else new do
      let before ← getThe LinkState
      let found ← attempt (lookupLocal r x (b :: bs))
      -- Only a use of the name lets the function see extensions.
      if !(← get).extended.isEmpty then
        modifyThe LinkState fun s => { s with added := before.added, followed := before.followed }
      match found with
      | .ok (some (some (.declared k n))) => if k != 0 then modify fun s => { s with needed := (k, n) :: s.needed }
      | .ok _ => pure ()
      | .error e => late e
      if let .name m k line := n then modify fun s => { s with shown := { s.shown with waiting := (line, x, m, k) :: s.shown.waiting } }
    if let .star m := form then
      if let .error e ← attempt (locate linkFuel file line m) then late e
  return (out, b)

/-- The statement `ts` of the innermost of the blocks `b :: bs`, renamed,
and that block with the names it binds. -/
def renameSimple (b : Block) (bs : List Block) (ts : List Token) : Walk (List Token × Block) := do
  let line := (ts.head?.map (·.line)).getD 0
  match ts with
  | t :: rest =>
    if t.tok == .ident "import" || t.tok == .ident "from" then return ← renameImport b bs ts
    let next := rest.head?.map (·.tok)
    let binds := match t.tok, next with
      | .ident "comptime", some (.ident x) => x != "assert"
      | .ident "var", _ | .ident "ref", _ => true
      | _, _ => false
    if !binds then
      let renamed ← renameUses (b :: bs) ts
      return (renamed, b)
    let ends (t : Tok) := t == .sym ":" || t == .sym "=" || (t == .sym "[")
    let (target, written) := splitOutside ends 0 [] rest
    let value ← match written with
      | ⟨.sym "[", l⟩ :: more => do
        let (group, after) := splitGroup more
        let (group, inner) ← renameParams (b :: bs) {} .type group
        pure (⟨.sym "[", l⟩ :: group ++ after.take 1 ++ (← renameUses (inner :: b :: bs) (after.drop 1)))
      | _ => renameUses (b :: bs) written
    if b.type then return (t :: target ++ value, b)
    let xs := patternNames target
    let mark := (← get).mark
    let redeclares (x : Name) : Bool := t.tok == .ident "comptime" && !b.file && inPrelude x
    let clash := xs.find? fun x => b.repeatsParameter bs x ||
      b.names.any fun (y, old) => x == y && (redeclares x || !(old matches .hidden))
    let before ← match clash with
      | some x => do
        let e ← reportName ⟨(← read).found.file, line, .duplicate, s!"invalid redefinition of '{x}'"⟩
        pure (useOf line e)
      | none => pure []
    let own (x : Name) : Bool := redeclares x ||
      ((if clash.isSome then b :: bs else bs).find? (·.names.any (·.1 == x))).any (·.hasOwn x)
    let target := target.map fun t => match t.tok with
      | .ident x => if xs.contains x && own x then { t with tok := .ident (redeclaredName mark x) } else t
      | _ => t
    let names := xs.reverse.map fun x => (x, if own x then LocalBinding.own (redeclaredName mark x) else .hidden)
    let b' := { b with names := names ++ b.names }
    let semicolon : List Token := [⟨.sym ";", line⟩]
    if before.isEmpty then return (t :: target ++ value, b')
    -- An unknown name in the type or the value of a variable comes first.
    if t.tok != .ident "comptime" && (← namesNothing (b :: bs) written) then
      return (t :: target ++ value ++ semicolon ++ before, b')
    return (before ++ semicolon ++ t :: target ++ value, b')
  | [] => return ([], b)

/-- The words that start a statement with a block, or go on with one. -/
def blockWords : List Name :=
  ["def", "struct", "trait", "if", "elif", "else", "while", "for", "try", "except", "finally", "with",
   "match", "case", "guard", "enum", "union"]

/-- Whether the name `n` in a handler `except n:` is a type to catch: the
bare name of a struct, of the program or of the library. -/
def catchesType (bs : List Block) (n : Name) : Walk Bool := do
  match ← resolveName bs n with
  | .ok (some (.declared k x)) =>
    let some (r, _) := (← getThe LinkState).read.find? (·.1.number == k) | return false
    return x == n && r.items.any (·.form == .declares .struct x)
  | .ok (some (.prelude x)) | .ok (some (.library x)) =>
    return (Check.preludeStructs ++ Check.importedStructs).contains x
  | _ => return false

/-- Whether the target `ts` of a `for` or a `with` is a place of a variable,
such as `xs[0]` or `p.x`, and no pattern. -/
def isPlace (ts : List Token) : Bool :=
  (ts.zip (ts.drop 1)).any fun (t, next) => (match t.tok with
    | .ident x => !conventionWords.contains x
    | _ => false) && [.sym "[", .sym ".", .sym "("].contains next.tok

/-- The target `ts` of a `for` or a `with` in the blocks `bs`, renamed, and
the names that it binds: those of a pattern, and none for a place. -/
def renameTarget (bs : List Block) (ts : List Token) : Walk (List Token × List Name) := do
  if isPlace ts then return (← renameUses bs ts, [])
  return (ts, patternNames ts)

/-- The header of a statement with a block, up to its `:`, renamed, and the
block that its body starts with. `head` holds the words before `ts`. -/
def renameCompound (b : Block) (bs : List Block) (word : Name) (comptimeWord : Bool) (ts : List Token) :
    Walk (List Token × Block) := do
  let all := b :: bs
  match word with
  | "def" => match ts with
    | t :: rest => do
      let (rest, body) ← renameHeader all { imports := true } true rest
      return (t :: rest, body)
    | [] => return ([], {})
  | "struct" | "trait" | "enum" | "union" => match ts with
    | t :: rest => do
      let (rest, body) ← renameHeader all { type := true } false rest
      return (t :: rest, body.asBody (← get).mark)
    | [] => return ([], {})
  | "for" =>
    let (target, rest) := splitOutside (· == .ident "in") 0 [] ts
    let (target, names) ← renameTarget all target
    return (target ++ (← renameUses all rest), { ({} : Block).bind names with imports := comptimeWord, compileTime := comptimeWord })
  | "except" => match ts with
    | [⟨.ident x, l⟩] =>
      if ← catchesType all x then return (← renameUses all [⟨.ident x, l⟩], {})
      return (ts, ({} : Block).bind [x])
    | _ =>
      let (caught, rest) := splitOutside (· == .ident "as") 0 [] ts
      return ((← renameUses all caught) ++ rest, ({} : Block).bind (patternNames (rest.drop 1)))
  | "with" => do
    let mut out : List Token := []
    let mut body : Block := {}
    let mut rest := ts
    for _ in ts do
      let (value, more) := splitOutside (· == .ident "as") 0 [] rest
      let (target, more) := splitOutside (· == .sym ",") 0 [] more
      let value ← renameUses (body :: all) value
      let (place, names) ← renameTarget (body :: all) (target.drop 1)
      out := out ++ value ++ target.take 1 ++ place ++ more.take 1
      body := body.bind names
      rest := more.drop 1
      if rest.isEmpty then break
    return (out, body)
  | _ =>
    let imports := comptimeWord || (b.comptimeIf && (word == "elif" || word == "else"))
    return (← renameUses all ts, { imports, compileTime := imports })

/-- The logical line `ts`, without its end, in the innermost of the blocks
`b :: bs`, renamed; that block after it; and the block that the lines
indented under it start with. -/
def renameLine (b : Block) (bs : List Block) : Nat → List Token → Walk (List Token × Block × Block)
  | 0, ts => return (ts, b, {})
  | n + 1, ts => do
    match ts with
    | [] => return ([], b, {})
    | t :: _ =>
      if t.tok == .sym "@" then return (ts, b, {})
      let isBlock (t : Option Tok) := match t with
        | some (.ident x) => blockWords.contains x
        | _ => false
      let prefixed := t.tok == .ident "comptime" || t.tok == .ident "async"
      let words := if prefixed then 1 else 0
      let head := ts.drop words
      if isBlock (head.head?.map (·.tok)) then
        let word := match head.head?.map (·.tok) with
          | some (.ident x) => x
          | _ => ""
        let (header, tail) := splitOutside (· == .sym ":") 0 [] (head.drop 1)
        let nested := if word == "def" && !b.type && !b.file then patternNames (header.take 1) else []
        let line := t.line
        let before ← if nested.any (b.repeatsParameter bs) then do
            let e ← reportName ⟨(← read).found.file, line, .duplicate, s!"invalid redefinition of '{nested.headD ""}'"⟩
            pure (useOf line e ++ [⟨.newline, line⟩])
          else pure []
        let b := b.bind nested
        let (header, body) ← renameCompound b bs word (t.tok == .ident "comptime") header
        let b := { b with comptimeIf := (t.tok == .ident "comptime" && word == "if") ||
          (b.comptimeIf && word == "elif") }
        let (inline, _, _) ← renameLineIn body (b :: bs) n (tail.drop 1)
        return (before ++ ts.take (words + 1) ++ header ++ tail.take 1 ++ inline, b, body)
      else
        let mut b := b
        let mut out : List Token := []
        let mut rest := ts
        for _ in ts do
          let (s, more) := splitOutside (· == .sym ";") 0 [] rest
          let (s, b') ← renameSimple b bs s
          b := b'
          out := out ++ s ++ more.take 1
          rest := more.drop 1
          if rest.isEmpty then break
        return (out, { b with comptimeIf := false }, {})
where
  /-- The statements on the line of a header, in the block of its body. -/
  renameLineIn (b : Block) (bs : List Block) : Nat → List Token → Walk (List Token × Block × Block) :=
    fun n ts => match n with
    | 0 => return (ts, b, {})
    | _ + 1 => do
      let mut b := b
      let mut out : List Token := []
      let mut rest := ts
      for _ in ts do
        let (s, more) := splitOutside (· == .sym ";") 0 [] rest
        let (s, b') ← renameSimple b bs s
        b := b'
        out := out ++ s ++ more.take 1
        rest := more.drop 1
        if rest.isEmpty then break
      return (out, b, {})

/-- The name of the declaration that the tokens `ts` write, after its
decorators, replaced by `f` of it. -/
def renameDeclared (f : Name → Name) : List Token → List Token
  | ⟨.ident k, l⟩ :: ⟨.ident x, l'⟩ :: rest =>
    if k == "async" then ⟨.ident k, l⟩ :: renameDeclared f (⟨.ident x, l'⟩ :: rest)
    else ⟨.ident k, l⟩ :: ⟨.ident (f x), l'⟩ :: rest
  | ts => ts

/-- The tokens `ts` of whole logical lines in the blocks `blocks`, renamed,
with the block that the last line opens. The first line declares a name of
the file if `declared` gives what it becomes. -/
def renameLines (declared : Option (Name → Name)) (blocks : List Block) (ts : List Token) :
    Walk (List Token × Block) := do
  let mut out : Array Token := #[]
  let mut blocks := blocks
  let mut under : Block := {}
  let mut line : List Token := []
  let mut declared := declared
  for t in ts do
    match t.tok with
    | .newline | .indent _ | .dedent =>
      unless line.isEmpty do
        modify ({ · with lineEnd := t.line })
        let ts := line.reverse
        let (ts, b, next) ← renameLine (blocks.headD { file := true }) (blocks.drop 1) (ts.length + 1) ts
        out := out ++ (match declared with
          | some f => renameDeclared f ts
          | none => ts).toArray
        declared := none
        unless blocks.isEmpty do blocks := b :: blocks.drop 1
        under := next
        line := []
      out := out.push t
      match t.tok with
      | .indent _ => blocks := under :: blocks
      | .dedent => blocks := blocks.drop 1
      | _ => pure ()
    | _ => line := t :: line
  return (out.toList ++ line.reverse, under)

/-- The item `i` of the file, a declaration, as it stands in the joined
program: with its own name and those of other declarations renamed. -/
def renameItem (i : Item) : Walk (List Token) := do
  let body := afterDecorators i.tokens.length i.tokens
  let (ts, _) ← renameLines (some (joinedName (← get).mark (← read).number)) [] body
  return i.tokens.take (i.tokens.length - body.length) ++ ts

end MojoGrimoire.Parse
