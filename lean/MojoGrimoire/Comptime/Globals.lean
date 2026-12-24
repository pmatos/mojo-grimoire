import MojoGrimoire.Comptime.Expression

/-!
A constant that is a place of the running program, `global_constant[c]()`
(#2079).

The place is a hidden variable that holds the value. It stands before the
statement that asks for it, and the call is one of a function that returns a
read-only reference to it. No function returns a reference to an argument that
fits in registers, so the variable of such a value is an array of it alone. The
reference dies with the block it is in: a function cannot return it. The value
has to be one of plain data, that needs no destruction.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The function that gives a constant as a place. -/
def globalConstant : Name := "global_constant"

/-- The function that stands in the program when the file imports
`global_constant`. -/
def constantMark : Name := "$globalConstant"

/-- The name of the function that returns a reference to its argument, of the
type `t`, which is declared when it is not. -/
def constantView (t : Ty) : M Name := do
  let f := s!"$constantView {Print.tyText t}"
  let st ← get
  if (findFun st.out f).isNone then
    let fd : FunDecl := ⟨f, [⟨.read, "x", t⟩], t, [.ret (some (.place (.var "x")))], some ["x"], .none⟩
    set { st with out := { st.out with
      funs := st.out.funs ++ [fd], order := st.out.order ++ [Decl.func st.out.funs.length] } }
  pure f

/-- Whether a call takes a value of the type `t` by itself, and not its place, where
`fuel` bounds the depth of the tuples in `t`, which may not be declared yet. -/
def takenByValue (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => byValueIn prog t || match t with
    | .struct s => isTupleName s && (appliedArguments prog s).any (·.all (takenByValue prog n))
    | _ => false

/-- Whether values of the type `t` are plain data, where `fuel` bounds the
depth of the types that it is made of. -/
def plainData (prog : Program) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => match t, tupleTypes? prog t, heldTy? prog t with
    | .num _, _, _ | .bool, _, _ | .fn .., _, _ | .noneType, _, _ => true
    | .array u _, _, _ => plainData prog n u
    | _, some us, _ => us.all (plainData prog n)
    | _, _, some u => plainData prog n u
    | .struct s, _, _ => (findStruct prog s).any fun sd =>
      sd.deinit.isNone && sd.fields.all (plainData prog n ·.2)
    | _, _, _ => false

/-- Whether the expression `e`, which gives a constant, is made only of numbers,
`Bool`s and literals of such values. -/
def plainValue : Nat → Expr → Bool
  | _, .int _ | _, .num _ | _, .bool _ => true
  | n + 1, .list t es => !(t matches .list _) && es.all (plainValue n)
  | _, _ => false

/-- Whether `g` is the `global_constant` that the file imports. -/
def callsGlobal (sc : Scope) (g : Name) : M Bool := do
  if g != globalConstant || (sc.names.lookup g).isSome then return false
  pure ((← get).source.funs.any (·.name == constantMark))

/-- Reads the call `global_constant[brackets](args)`. -/
def globalCall (r : Reader) (sc : Scope) (brackets : List BracketArg) (args : List Expr) : M Expr := do
  let wrong := erroneous sc (.arityMismatch globalConstant 0 (max 1 args.length))
  unless args.isEmpty do return ← wrong
  match brackets with
  | [(none, e)] | [(some "value", e)] =>
    let .value e u ← r.meaning { sc with static := true } .unknown e | outside "a type as a constant"
    -- The text of a literal is never copied, so its place does not matter.
    if e matches .str _ then return e
    let st ← get
    if let .struct s := u then
      if let some sd := findStruct st.out s then
        if sd.copying == .none then return ← erroneous sc (.typeMismatch (.struct "Copyable") u)
    unless st.checking || plainData st.out 100 u do
      -- A type of tuples that nothing else names is not declared yet.
      unless isAppliedTy u do reject sc (.violatedConstraint .bool globalConstant)
      unless plainValue 100 e do outside "a tuple with a text or a list as a global constant"
    if sc.static then return e
    let x ← freshName "constant"
    let place (t : Ty) (e : Expr) : M Expr := do
      modify fun st => { st with places := st.places ++ [.decl x t (some e)] }
      pure (.call (← constantView t) [.place (.var x)])
    if takenByValue st.out 100 u then
      return .place (.index (.deref "$refItem" (← place (.array u 1) (.list (.array u 1) [e]))) (.int 0))
    place (writtenTy u) (typed u e)
  | _ => wrong

/-- Reads a statement with `x`, and gives the statements that declare the places
of constants that it asks for, which go before it. Those of a statement that it
stands in are left to that one. -/
def withPlaces {α : Type} (x : M α) : M (α × List Stmt) := do
  let outer := (← get).places
  modify fun st => { st with places := [] }
  let a ← x
  modifyGet fun st => ((a, st.places), { st with places := outer })

end MojoGrimoire.Comptime
