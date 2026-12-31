import MojoGrimoire.Comptime.LambdaArguments
import MojoGrimoire.Comptime.OpenCalls
import MojoGrimoire.Comptime.Places

/-!
Calls of values: of a closure, and of a value of a function type (#937).

A closure takes, beside its arguments, the variables that it refers to. One
with parameters in brackets gets them where it is called.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Calls the value at the place `p`, a closure or one of a function type, with
`brackets` in brackets. A closure takes the variables that it refers to
too. -/
def callValueAt (r : Reader) (sc : Scope) (p : Place) (brackets : List BracketArg) (args : List Expr) :
    M Expr := do
  noteCalled sc p (typeOf sc (.place p))
  let isOpen ← isOpenClosure sc p
  let args ← if isOpen then withLambdas r sc (do openCallees (← typeOf sc (.place p))) args else pure args
  let args ← ownArgs sc p (typeOf sc (.place p)) (← args.mapM (r.expr sc))
  if isOpen then
    if let some (.struct s) ← typeOf sc (.place p) then
      let (brackets, args) ← throughValue sc p s brackets args
      let m ← methodOpen r sc s "__call__" "" (some (.place p)) brackets (args ++ (← hiddenArgs (s ++ ".__call__")))
      if m.startsWith "$error" then return .call m []
      return .method p m (args ++ (← hiddenArgs (s ++ "." ++ m)))
  let more ← valueArgs sc p
  let named := args.any fun e => (splitKeyword e).1.isSome
  if named then if let some (.struct _) ← typeOf sc (.place p) then
    return .method p "__call__" (args ++ more)
  match p with
  | .var f => pure (.call f (args ++ more))
  | p => pure (if more.isEmpty then .callValue .unknown (.place p) args else .method p "__call__" (args ++ more))

/-- Calls the open declaration `m`, which `x` names, with `brackets` in brackets and the arguments
`args`, as its type says when it has one (`throughFunction`). `call` is the text of the call. -/
def callNamed (r : Reader) (sc : Scope) (x call : Name) (m : Meaning) (brackets : List BracketArg)
    (args : List Expr) : M Expr := do
  let (m, held) := heldType? m
  if let some e := markIn? args then return e
  if let (some (.struct k), true) := (held, (← get).checking) then
    -- The type has the first errors of the call, its claims too: a function that has only its signature is called.
    let typed ← match (← get).openValues.lookup (typedAs ++ k) with
      | some f => pure (.family f [] [])
      | none => do
        let f := s!"typed__f{(← get).fresh}"
        modify fun st => { st with fresh := st.fresh + 1, openValues := (typedAs ++ k, f) :: st.openValues }
        declareTyped f k
    let e ← callFamily r sc call 100 typed brackets args
    if !sc.static || (markIn? [e]).isSome then return e
  let (brackets, args) ← throughFunction sc x m held brackets args
  (markIn? args).elim (callFamily r sc call 100 m brackets args) pure

/-- Calls the value of the expression `c`, which is no place of the program, with
`args`: a function that a `lambda` made, a closure, or a value of a function
type. -/
def callResult (r : Reader) (sc : Scope) (t : Ty) (c : Expr) (args : List Expr) : M Expr := do
  match c with
  | .place (.var g) =>
    if (findFun (← get).out g).isSome then return .call g (args ++ (← hiddenArgs g))
  | _ => pure ()
  let p := match c with | .place q => q | c => .var (Print.exprText 0 c)
  noteCalled sc p (typeOf sc c)
  let args ← ownArgs sc p (typeOf sc c) args
  if (← get).closures.isEmpty && !(← get).opens then return .callValue t c args
  match ← typeOf sc c with
  | some (.struct s) =>
    if (← isClosure (.struct s)) || (signature? (← get).source (s ++ ".__call__")).isSome then
      let q ← match c with
        | .place q => pure q
        | c => heldPlaceOf c
      if ← isOpenClosure sc q then return ← callValueAt r sc q [] args
      return .method q "__call__" (args ++ (← hiddenArgs (s ++ ".__call__")))
  | _ => pure ()
  pure (.callValue t c args)

/-- The call `e` where each closure that is made as the argument for a `mut` parameter is a
variable of its own, which the call can change (#2504). -/
def withMutClosures (e : Expr) : M Expr := do
  let st ← get
  if st.closures.isEmpty then return e
  let made? (a : Expr) : Option Expr := match (splitKeyword a).2 with
    | a@(.call c _) | .place (.deref _ a@(.call c _)) => if (st.closures.lookup c).isSome then some a else none
    | _ => none
  let through (called : List (Name × List Param)) (args : List Expr) : M (List Expr) := do
    if !args.any (made? · |>.isSome) then return args
    let changed : List Param := called.flatMap fun (_, ps) => ps.filter (·.conv == .mutable)
    if changed.isEmpty then return args
    let some taken := called.findSome? fun (key, ps) =>
      (bindArgs ((formalParams st.out key ps).map (·.2)) (args.map (splitKeyword · |>.1))).toOption.map (ps.zip ·) | return args
    args.zipIdx.mapM fun (a, i) => do
      let (some value, true) := (made? a, taken.any fun (p, j) => j == some i && p.conv == .mutable) | return a
      let x := s!"lambda__v{(← get).fresh}"
      modify fun st => { st with fresh := st.fresh + 1, places := st.places ++ [.decl x .unknown (some value)] }
      pure ((splitKeyword a).1.elim (.place (.var x)) (keywordArg · (.place (.var x))))
  match e with
  | .call f args => .call f <$> through ((st.out.funs.filter (·.name == f)).map (f, ·.params)) args
  | .method q m args =>
    let methods := st.out.structs.flatMap fun sd => sd.methods.zipIdx.filterMap fun (fd, k) =>
      if fd.name == m then some (sd.name ++ "." ++ m, if sd.staticAt k then fd.params else fd.params.drop 1) else none
    .method q m <$> through methods args
  | e => pure e

/-- Whether the struct `s` of the program has a field `m` that is a closure. -/
def closureField? (s m : Name) : M Bool := do
  match (findStruct (← get).out s).bind (·.fields.lookup m) with
  | some t => isClosure t
  | none => pure false

end MojoGrimoire.Comptime
