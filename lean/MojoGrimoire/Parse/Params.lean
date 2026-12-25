import MojoGrimoire.Parse.PointerSyntax
import MojoGrimoire.Parse.WriteTo
import MojoGrimoire.Check.TypeNames

/-!
The parsing of the parameters of a function: their conventions, their types
and default values, and the markers among them.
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
  | some (.ident k), some (.ident _) | some (.ident k), some (.sym "*") | some (.ident k), some (.sym "**") =>
    let c? : Option Conv := match k with
      | "var" => some .owned
      | "ref" => some .ref
      | _ => none
    if c?.isSome then let _ ← next
    pure c?
  | _, _ => pure none

/-- Reads the convention of a parameter (`conv`), `read` when none is written,
and for `ref [o]` the places of the origin `o` (#1822). A `ref` whose origin may
be changed, `[o: MutOrigin]`, is passed as `mut` is. The origin `_` says
nothing. -/
def refConv (fuel : Nat) : P (Conv × List OriginPart) := do
  unless (← atKw "ref") && (← peek2) == some (.sym "[") do return ((← conv).getD .read, [])
  let _ ← next
  let _ ← next
  if (← atKw "_") && (← peek2) == some (.sym "]") then
    let _ ← next
    let _ ← next
    return (.ref, [])
  let os ← refPlaces [] fuel
  if os.any (untrackedResults.contains ·.root) then fail "a parameter with an origin of the library"
  pure (if os.all (·.canChange? == some true) then .mutable else .ref, os)

/-- Reads the marker `/` or `*` that stands where a parameter may start, if
one does, and the comma after it, and records it (`PState.paramMarkers`,
#1740). The parameters before `/` are positional-only, and those after `*`
keyword-only, so `/` comes after a parameter and `*` before one, each at
most once and `/` first. -/
def marker : P Unit := do
  let { paramMarkers := m, paramCount := k, .. } ← get
  if (← atSym "/") && ((← peek2) == some (.sym ",") || (← peek2) == some (.sym ")")) then
    if m.slash.isSome then fail "cannot have two '/' markers"
    if m.star.isSome then fail "cannot specify '/' marker after '*' marker"
    if k == 0 then fail "'/' marker cannot be used at the start of the argument list"
    let _ ← next
    let _ ← acceptSym ","
    modify fun s => { s with paramMarkers := { m with slash := some k } }
  if (← atSym "*") && ((← peek2) == some (.sym ",") || (← peek2) == some (.sym ")")) then
    if m.star.isSome then fail "cannot have two '*' markers"
    let _ ← next
    unless ← acceptSym "," do fail "'*' marker is not allowed at end of argument list"
    if ← atSym ")" then fail "'*' marker is not allowed at end of argument list"
    modify fun s => { s with paramMarkers := { s.paramMarkers with star := some k } }

/-- Reads the name of a parameter of the convention `c`. After a `*` it is one
that takes any number of arguments, and gets a name that says so (`packName`,
#1917). It counts as the `*` marker too: a parameter list has one of them at
most, and those after it take only their names. Its convention is `imm`, `mut`
or `var`. After `**` it takes the arguments given by other names, and is `var`. -/
def paramName (c : Conv) : P Name := do
  if ← acceptSym keywordsMark then
    unless c == .owned do fail "variadic keyword arguments only support the 'var' convention"
    return keywordsMark ++ (← nonDiscardName)
  unless ← acceptSym "*" do return ← nonDiscardName
  let { paramMarkers := m, paramCount := k, .. } ← get
  if m.star.isSome then fail "cannot have two '*' markers in the same argument list"
  match c with
  | .out => fail "'out' convention must not be variadic"
  | .ref => fail "variadic isn't supported with this convention"
  | _ => modify fun s => { s with paramMarkers := { m with star := some (k + 1) } }
  packName <$> nonDiscardName

/-- What stands for the type of a parameter that is written without one: an error of
its signature, and not of its form. -/
def untypedTy : Ty := Check.indexErrorType (.invalidType .unknown)

/-- Reads parameters up to `)`. An ordinary method's first input may
omit its type, including after a leading `out` result. A later input
named `self` still needs a type. The `out` parameter of an initializer has the
type of the struct, and any other the type `None`. A
parameter not passed `mut` or `out` may have a default value, `x: T = e`,
which waits in `PState.paramDefaults`; every parameter after one with a
default has one, but for the keyword-only ones after `*` (`marker`). `value`
and `type` read an expression and a type. Any other parameter with no type is of
the type `unknown`, which the parameters of a `lambda` get from where it stands, and
which the checker rejects in a function. -/
def params (value : Nat → P Expr) (type : Nat → P Ty) (selfTy : Option Ty) (init : Bool) :
    Nat → Bool → P (List Param)
  | 0, _ => fail "too many parameters"
  | n + 1, first => do
    marker
    if (← atSym "/") || (← atSym "*") then marker
    if ← acceptSym ")" then return []
    let (c, os) ← refConv n
    let x ← paramName c
    unless os.isEmpty do
      modify fun s => { s with paramMarkers := { s.paramMarkers with refs := s.paramMarkers.refs ++ [(x, os)] } }
    let receiver := first && !init && c != .out
    if selfTy.isSome && first && packOf? x == some "self" then fail "'self' argument must not be variadic"
    let t ← if ← acceptSym ":" then do
        if ← acceptSym "*" then
          if (packOf? x).isNone then fail "variadic unpacking with '*' requires a variadic argument"
          let .struct s ← type n | fail "expected the name of types after `*`"
          pure (packTy s) else
        if ← atSomeFunction then
          let _ ← next
          let _ ← next
          let t ← type n
          expectSym "]"
          pure (match t with
            | .struct k => .struct (someName [k])
            | t => t)
        else match ← someType with
        | some t => pure t
        | none => type n
      else
      match selfTy with
      | some t =>
        if receiver && (packOf? x).isSome then fail "'self' argument must not be variadic"
        else if receiver || (x == "self" || init) && c == .out || x == "self" && init then pure t
        else if c == .out then pure Ty.noneType
        else pure (if init then untypedTy else Ty.unknown)
      | none => if c == .out then pure Ty.noneType else pure (if untyped then Ty.unknown else untypedTy)
    let p : Param := ⟨c, x, t⟩
    if ← acceptSym "=" then
      if x.startsWith "*" then fail "variadic arguments must not have defaults"
      if c == .mutable || c == .out then fail "'mut' and 'out' arguments must not have defaults"
      let e ← value n
      modify fun s => { s with paramDefaults := s.paramDefaults ++ [(x, e)] }
    else unless (← get).paramDefaults.isEmpty || (← get).paramMarkers.star.isSome || c == .out ||
        (keywordsOf? x).isSome do
      fail "required positional argument follows optional positional argument"
    modify fun s => { s with paramCount := s.paramCount + 1 }
    if ← acceptSym "," then
      if (keywordsOf? x).isSome && !(← atSym ")") then fail "'**' marker must be at end of argument list"
      pure (p :: (← withLocals [bareName x] (params value type selfTy init n (first && c == .out))))
    else
      expectSym ")"
      pure [p]

/-- Reads the names of an origin, `[a, b]`, after its `[`. The origin of a
view `s`, among the names `views`, is written `s.origin`: `s` itself is the
place of the view, which the model does not follow (#1225). An origin that names
no variable stands under one of `untrackedResults`. -/
def originNames (views : List Name) : Nat → P (List Name)
  | 0 => fail "an origin too long"
  | n + 1 => do
    let x ← name
    let x := (← untrackedName? x).getD x
    if views.contains x then
      expectSym "."
      expectKw "origin"
    if ← acceptSym "," then pure (x :: (← originNames views n)) else
      expectSym "]"
      pure [x]

end MojoGrimoire.Parse
