import MojoGrimoire.Parse.Block
import MojoGrimoire.Parse.WriteTo

/-!
The parsing of a function's declaration: its name, its type parameters
with their bounds, its parameters with their conventions, `raises`, its
result and its body, a block of `MojoGrimoire.Parse.Block`. A method reads
the same way, with its struct for the type of a receiver written without
one. A parameter or a free function named `_` is a syntax error; a method
may have that name (#406, #770).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Reads an argument convention, if one is next. `imm` is the immutable
convention, which the checker calls `read`. As in the compiler, `read` where
a parameter starts is an error, and `owned` is a name. `mut`, `out` and
`deinit` where a parameter starts are conventions whatever follows them
(#78); `var` and `ref` are keywords. -/
def conv : P (Option Conv) := do
  match ← peek, ← peek2 with
  | some (.ident "read"), _ => fail "`read` was removed; use `imm`"
  | some (.ident "imm"), _ => let _ ← next; pure (some .read)
  | some (.ident "mut"), _ => let _ ← next; pure (some .mutable)
  | some (.ident "out"), _ => let _ ← next; pure (some .out)
  | some (.ident "deinit"), _ => let _ ← next; pure (some .deinit)
  | some (.ident k), some (.ident _) =>
    let c? : Option Conv := match k with
      | "var" => some .owned
      | "ref" => some .ref
      | _ => none
    if c?.isSome then let _ ← next
    pure c?
  | _, _ => pure none

/-- Reads parameters up to `)`. An ordinary method's first input may
omit its type, including after a leading `out` result. A later input
named `self` still needs a type. An initializer keeps its `out self`. A
parameter passed `imm` or `var` may have a default value, `x: T = e`,
which waits in `PState.paramDefaults`; every parameter after one with a
default has one. In an initializer, `*,` makes the parameters after it
keyword-only (`PState.keywordOnly`). -/
def params (selfTy : Option Ty) (init : Bool) : Nat → Bool → P (List Param)
  | 0, _ => fail "too many parameters"
  | n + 1, first => do
    if ← acceptSym ")" then return []
    if init && (← peek) == some (.sym "*") && (← peek2) == some (.sym ",") then
      let _ ← next
      let _ ← next
      modify fun s => { s with keywordOnly := true }
    let c := (← conv).getD .read
    let x ← nonDiscardName
    let receiver := first && !init && c != .out
    let t ← if ← acceptSym ":" then do
        match ← someType with
        | some t => pure t
        | none => annotation n
      else
      match selfTy with
      | some t =>
        if receiver || (x == "self" && (init || c == .out)) then pure t
        else if !init && c != .out then pure Ty.unknown
        else fail s!"the parameter `{x}` has no type"
      | none => fail s!"the parameter `{x}` has no type"
    let p : Param := ⟨c, x, t⟩
    if ← acceptSym "=" then
      unless c == .read || c == .owned do fail "only `imm` and `var` parameters may have defaults"
      let e ← expr n
      modify fun s => { s with paramDefaults := s.paramDefaults ++ [(x, e)] }
    else unless (← get).paramDefaults.isEmpty do
      fail "required positional argument follows optional positional argument"
    if ← acceptSym "," then
      pure (p :: (← withLocals [x] (params selfTy init n (first && c == .out))))
    else
      expectSym ")"
      pure [p]

/-- Reads the names of an origin, `[a, b]`, after its `[`. -/
def originNames : Nat → P (List Name)
  | 0 => fail "an origin too long"
  | n + 1 => do
    let x ← name
    if ← acceptSym "," then pure (x :: (← originNames n)) else
      expectSym "]"
      pure [x]

/-- Reads the bounds of a type parameter after its `:`, traits joined by
`&`. -/
def bounds : Nat → P (List Name)
  | 0 => fail "a bound too long"
  | n + 1 => do
    let k ← name
    if ← acceptSym "&" then pure (k :: (← bounds n)) else pure [k]

/-- Reads the type parameters of a function after its `[`, each a name
with its bounds, if any, up to the `]` (#1333). -/
def typeParams : Nat → P (List (Name × List Name))
  | 0 => fail "a parameter list too long"
  | n + 1 => do
    let t ← name
    let bs ← if ← acceptSym ":" then bounds n else pure []
    if ← acceptSym "," then pure ((t, bs) :: (← typeParams n)) else
      expectSym "]"
      pure [(t, bs)]

/-- The name of an initializer whose parameters after `out self` are
keyword-only, `ps`: the copy initializer, `*, copy: Self`, or the move
initializer, `*, deinit move: Self` (`copyInitName`, #1594). Any other
keyword-only parameter is a syntax error. -/
def keywordInit (selfTy : Option Ty) (ps : List Param) : P Name :=
  match selfTy, ps with
  | some t, [⟨.out, "self", _⟩, ⟨.read, "copy", u⟩] =>
    if u == t || u == .struct "Self" then pure copyInitName else bad
  | some t, [⟨.out, "self", _⟩, ⟨.deinit, "move", u⟩] =>
    if u == t || u == .struct "Self" then pure moveInitName else bad
  | _, _ => bad
where bad := fail "expected a name"

/-- Reads a function, from its `def`, with the type of `self` for a
method, and records it with the lines where its statements start, and with
the struct it belongs to, the line of its `def` and whether it declares
`raises`. A function or a method may take type parameters, which it
leaves in the parser's state (`PState.typeParams`), and the default
values of its parameters go to `PState.defaults`, under its name, or
`S.m` for a method. -/
def funDecl (selfTy : Option Ty) (fuel : Nat) : P FunDecl := do
  modify fun s =>
    { s with lines := [], nextRef := 0, typeParams := [], paramDefaults := [], keywordOnly := false }
  let line ← curLine
  let f ← if selfTy.isSome then memberName else nonDiscardName
  if ← acceptSym "[" then
    let tps ← typeParams fuel
    modify fun s => { s with typeParams := tps }
  expectSym "("
  let ps ← params selfTy (f == "__init__") fuel true
  let (ps, tps, writers) := writerParams (← get).imports ps (← get).typeParams
  modify fun s => { s with typeParams := tps }
  let f ← if (← get).keywordOnly then keywordInit selfTy ps else pure f
  let names := ps.map (·.name)
  let raises ← acceptKw "raises"
  let arrow ← acceptSym "->"
  let (origin, result) ← if arrow then
      let origin ← if ← acceptKw "ref" then
          expectSym "["
          pure (some (← originNames fuel))
        else pure none
      -- A result starting with `lambda:` requires an expression after
      -- the colon. Report the first token of that expression (#1012).
      if (← atKw "lambda") && (← peek2) == some (.sym ":") then
        let _ ← next
        let _ ← next
        if (← peek) == some .newline then
          let _ ← next
          -- The final dedents and newline carry the line past EOF.
          if (← get).toks.all (fun t => t.tok == .dedent || t.tok == .newline) then
            throw ⟨(← curLine) - 1, "expected a lambda body"⟩
        fail "expected a lambda body"
      pure (origin, ← withLocals names (annotation fuel))
    else pure (none, .noneType)
  if ps.countP (·.conv == .out) > 1 then
    fail "function may not have multiple 'out' arguments"
  if arrow && ps.any (·.conv == .out) then
    fail "functions must not declare both an 'out' argument and a return type"
  let body ← withLocals names (withCtx (block true fuel))
  writerMisused writers body
  let fd : FunDecl := ⟨f, ps, result, body, origin, raises⟩
  let owner := match selfTy with
    | some (.struct s) => some s
    | _ => none
  let d : Declared := ⟨owner, line, fd, raises⟩
  modify fun s => { s with bodies := (d, s.lines.reverse) :: s.bodies,
                           declared := d :: s.declared }
  let ds := (← get).paramDefaults
  unless ds.isEmpty do
    modify fun s => { s with defaults := s.defaults ++ [(owner.elim f (· ++ "." ++ f), ds)] }
  pure fd

/-- The decorators of a method: `@staticmethod`, whose method takes no
receiver, and `@implicit`, which makes an initializer a conversion
(`MojoGrimoire.Parse.implicitInit?`). -/
inductive MethodDecorator where
  | static
  | implicit
  deriving BEq

/-- Reads the decorator of a struct's or a trait's method, on a line of its
own before the method's `def`, if there is one. Any other decorator there is
a syntax error. -/
def methodDecorator : P (Option MethodDecorator) := do
  unless ← acceptSym "@" do return none
  let d ← name
  let decorator ← match d with
    | "staticmethod" => pure MethodDecorator.static
    | "implicit" => pure MethodDecorator.implicit
    | _ => fail s!"unknown decorator @{d}"
  expectNewline
  if ← atKw "fn" then fnRemoved
  unless ← atKw "def" do fail s!"expected a method after @{d}"
  pure (some decorator)

/-- Rejects the decorator `d` of the method `fd`, which was just read, where
it is `@implicit` and the method is no `__init__` that one positional
argument can call. -/
def checkImplicit (d : Option MethodDecorator) (fd : FunDecl) : P Unit := do
  unless d == some .implicit do return
  unless fd.name == "__init__" do fail "'@implicit' may only be applied to '__init__' methods"
  let defaults := (← get).paramDefaults
  let required := fd.params.tail.filter fun p => p.conv != .out && !defaults.any (·.1 == p.name)
  unless fd.params.length ≥ 2 && required.length ≤ 1 do
    fail "'@implicit' initializers must accept a single positional argument value"

end MojoGrimoire.Parse
