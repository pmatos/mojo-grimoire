import MojoGrimoire.Comptime.Arguments
import MojoGrimoire.Core.Foreign

/-!
The call of a C function, `external_call["labs", Int](n)` (#1907). The name of
the function and the type of its result are known at compile time, and the call
that runs is one of a function value (`MojoGrimoire.Core.foreignName`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether `g` is the `external_call` that the file imports. -/
def callsForeign (sc : Scope) (g : Name) : M Bool := do
  if g != externalCall || (sc.names.lookup g).isSome then return false
  pure ((← get).source.constants.any fun c => c.name == g && c.isForeign)

/-- The name of the C function that the argument `e` in brackets gives: a
string literal, or a constant or a parameter that is one, a `String` too. In
the pass that checks each declaration it may not be known, and is empty. -/
def foreignCallee (r : Reader) (sc : Scope) (e : Expr) : M Name := do
  let text? : Expr → Option String
    | .call "String" [e] => literalText? e
    | e => literalText? e
  if let .value v _ ← r.meaning sc .unknown e then
    if let some s := text? v then return s
  let _ ← r.meaning sc staticString e
  if (← get).checking then pure "" else outside "a C function whose name is no literal"

/-- Whether values of the type `t` fit in registers, where `fuel` bounds the
depth of the types it is made of. One that the program does not declare is
left to `MojoGrimoire.Parse.foreignOutside`. -/
def fitsRegisters (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => match t, tupleTypes? prog t, heldTy? prog t with
    | .noneType, _, _ | .struct "NoneType[]", _, _ => true
    -- A pointer fits, whatever it points to.
    | .listIter _ (.pointer ..), _, _ => true
    | .fn ps r _, _, _ => (appliedGeneric? r).isNone || ps.toList.all (fitsRegisters prog n ·.2.2)
    | _, some us, _ => us.all (fitsRegisters prog n)
    | _, _, some u => fitsRegisters prog n u
    | .struct s, _, _ => (findStruct prog s).isNone || conformsTo prog t "RegisterPassable" ||
      conformsTo prog t "TrivialRegisterPassable"
    | _, _, _ => conformsTo prog t "RegisterPassable" || conformsTo prog t "TrivialRegisterPassable"

/-- The type of the result that the argument `e` in brackets gives: `NoneType`
for a C function that gives nothing. `None` is a value and no type here. -/
def foreignResult (r : Reader) (sc : Scope) (e : Expr) : M Ty := do
  if isOpen (none, e) then reject sc (.arityMismatch externalCall 2 1)
  if e == .place (.var "NoneType") then return noneTy
  let trait : Ty := .struct "RegisterPassable"
  match e == .place (.var "None"), ← typeOrTraits? r sc e with
  | false, some (.type t) =>
    unless fitsRegisters (← get).out 100 t do reject sc (.typeMismatch trait t)
    pure t
  | none_, _ =>
    if let .place p := e then
      if let some (g, _) := bracketed? p then
        if preludeNonTraits.contains g then outside s!"`{g}` as the type of the result of a C function"
    if let .place (.var x) := e then
      if !none_ && (← r.known sc (.var x)).isNone then reject sc (.unknownVariable x)
    reject sc (.typeMismatch trait .unknown)

/-- Reads the call `external_call[NAME, R](args)`, whose arguments in brackets
are `brackets`. Further ones that are types change nothing, and
`num_fixed_args` tells how many arguments a function such as `printf` names, at
most all of them. An error of the arguments `args` comes before one of the
brackets, but for a name that is not there. -/
def foreignCall (r : Reader) (sc : Scope) (brackets : List BracketArg) (args : List Expr) : M Expr := do
  let named := args.map splitKeyword
  let args ← (named.map (·.2)).mapM (r.expr sc)
  let static := { sc with static := true }
  let read : M (Name × Option Nat × Ty) := do
    if let some x := named.findSome? (·.1) <|> brackets.findSome? fun (x, _) => x.filter (· != "num_fixed_args") then
      reject sc (.unexpectedKeyword x)
    match brackets.filter (·.1.isNone) with
    | (_, f) :: (_, t) :: _ =>
      let fixed ← match brackets.lookup (some "num_fixed_args") with
        | none => pure none
        | some e => match ← r.meaning static .int e with
          | .value e _ =>
            if (constInt e).any (· > (args.length : Int)) then outside "a `num_fixed_args` greater than the arguments"
            pure ((constInt e).map Int.toNat)
          | _ => if (← get).checking then pure none else outside "a `num_fixed_args` that is no number"
      pure (← foreignCallee r static f, fixed, ← foreignResult r static t)
    | given => reject sc (.arityMismatch externalCall 2 given.length)
  let call (f : Name) (t : Ty) (args : List Expr) (fixed : Option Nat := none) : Expr :=
    .callValue (.fn .nil t .abiC) (.funRef (foreignName f fixed)) args
  caught (do let (f, fixed, t) ← read; pure (call f t args fixed)) fun
    | e@(.unknownVariable _) | e@(.unknownStruct _) => erroneous sc e
    | e => do pure (call "" .int (args ++ [← erroneous sc e]))

/-- The name by which the library's own text calls the function at an address (#2506,
`MojoGrimoire.Parse.dynamicSource`). -/
def addressCallee : Name := "$libraryCall"

/-- Reads the call `addressCallee[R](address, args)`: one of the C function there, for a
result of the type `R`, which passes `args` as `external_call` does. -/
def addressCall (r : Reader) (sc : Scope) (brackets : List BracketArg) (args : List Expr) : M Expr := do
  let args ← args.mapM (r.expr sc)
  let [(_, e)] := brackets | outside "a call of a function at an address with no type"
  let some (.type t) ← typeOrTraits? r sc e | outside "a call of a function at an address with no type"
  pure (.callValue (.fn .nil t .abiC) (.funRef (foreignName addressedFunction)) args)

/-- Reads `external_call[NAME, R]` with no call: a function that takes nothing,
since what a C function takes is known only from its call. -/
def foreignFunction (r : Reader) (sc : Scope) (brackets : List BracketArg) : M Expr := do
  let call ← foreignCall r sc brackets []
  let .callValue (.fn _ t _) _ [] := call | pure call
  let f ← freshName externalCall
  modify fun st => { st with out := { st.out with
    funs := st.out.funs ++ [{ name := f, params := [], result := t, body := [.ret (some call)] }] } }
  pure (.funRef f)

end MojoGrimoire.Comptime
