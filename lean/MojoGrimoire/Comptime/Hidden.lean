import MojoGrimoire.Comptime.Captures
import MojoGrimoire.Comptime.Names
import MojoGrimoire.Parse.LibraryOrigins

/-!
The variables that a call passes for the closures among its arguments (#937).

A closure holds no reference: what it captures by reference is a parameter of
its body, and each call passes the variable. Which one it is is known from the
type of the closure, since each `def` has its own. A function that takes a
closure takes the variables that it refers to as well, to pass them on, and
so does a method of a struct that holds one
(`tests/sweep/closures/README.md`, point 6).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- A number that no other declaration inside a function has. -/
def nextNumber : M Nat := modifyGet fun st => (st.fresh, { st with fresh := st.fresh + 1 })

/-- The names in scope in a function inside the one around `sc`, where `own`
says what its own ones stand for. -/
def innerNames (sc : Scope) (own : List (Name × Meaning)) : List (Name × Meaning) :=
  own ++ ("self", .uncaptured) :: sc.names.map fun (x, m) => (x, if m.isVariable then .uncaptured else m)

/-- What surrounds the declaration `x` of the program, when it stands inside a
function. -/
def envOf (x : Name) : M Env := do pure (((← get).envs.lookup x).getD {})

/-- The structs of the closures that a value of the type `t` holds. -/
def closuresOf (t : Ty) : M (List Name) := do
  let st ← get
  if st.closures.isEmpty then return []
  pure (closuresIn st.out st.closures writtenTy 100 t).eraseDups

/-- The start of the name of a function that makes a closure for nothing. It
calls none, and so takes no variable for one. -/
def unusedMark : Name := "unused__c"

/-- The function `fd`, called `key`, with a parameter for each variable that
the closures among its arguments refer to. A closure's own call has those
of the closure already, under the name `written` of the declaration. -/
def withHidden (key written : Name) (fd : FunDecl) : M FunDecl := do
  let st ← get
  let makes := key.startsWith unusedMark || st.closures.any fun (c, _) => key == c ++ ".__init__"
  if st.closures.isEmpty || makes then return fd
  let old := if st.closures.any fun (c, _) => written == c ++ ".__call__" then
    (st.passes.lookup written).getD [] else []
  let mut hidden := old
  let mut params : List Param := []
  for p in fd.params do
    if p.conv == .out || old.any (·.param == p.name) then continue
    let own := match p.ty with
      | .struct s => p.name == "self" && (st.closures.lookup s).isSome
      | _ => false
    if own then continue
    for c in ← closuresOf p.ty do
      for ((x, conv, t), index) in ((st.closures.lookup c).getD []).zipIdx do
        let param := s!"{x}__of{hidden.length}"
        hidden := hidden ++ [{ param, closure := c, index }]
        -- The function cannot name the places of the caller that a pointer leads to.
        params := params ++ [⟨conv, param, withParameters param (originsIn t).eraseDups t⟩]
  if hidden.isEmpty then return fd
  modify fun st => { st with passes := (key, hidden) :: st.passes }
  pure { fd with params := fd.params ++ params }

/-- Where the variables stand that the closures refer to, in a function that
takes the parameters `hs` for them. -/
def hiddenRefs (hs : List Hidden) : List (Name × List Place) :=
  let closures := (hs.map (·.closure)).eraseDups
  closures.map fun c =>
    let own := hs.filter (·.closure == c)
    let count := own.foldl (fun n h => max n (h.index + 1)) 0
    (c, (List.range count).filterMap fun i => (own.find? (·.index == i)).map (.var ·.param))

/-- The arguments that a call of `key` passes beside the written ones. -/
def hiddenArgs (key : Name) : M (List Expr) := do
  let hs := ((← get).passes.lookup key).getD []
  let refs := (← get).refs
  let args ← hs.mapM fun h => do
    match (refs.lookup h.closure).bind (·[h.index]?) with
    | some p => pure (keywordArg h.param (.place p))
    | none => outside "a closure used where the variables that it refers to are not known"
  -- What the call passes, the statement need not keep.
  modify fun st => { st with kept := st.kept.filter fun (c, _) => !hs.any (·.closure == c) }
  pure args

/-- The arguments that a call `p.m(args)` of the method `m` of a value of the struct `x` passes beside the
written ones. `deinit_with` of a type of the library and `binary_search_by` of a view pass
those of the closure on. -/
def methodPasses (sc : Scope) (x m : Name) (args : List Expr) : M (List Expr) := do
  let (x, m) := if m.startsWith "deinit_with" && (← sourceStruct? x).isNone then ("", "deinit_with") else (x, m)
  match x, m, args with
  | "", "deinit_with", [f@(.place _)] | "", "binary_search_by", [f@(.place _)] => match ← typeOf sc f with
    | some (.struct s) => pure ((← hiddenArgs (s ++ ".__call__")).map (splitKeyword · |>.2))
    | _ => pure []
  | _, _, _ => hiddenArgs (heldStruct x ++ "." ++ m)

/-- Records that the current statement uses a value of the type of `p`, and so
the variables that the closures in it refer to. -/
def keep (sc : Scope) (p : Place) : M Unit := do
  let refs := (← get).refs
  if refs.isEmpty || sc.static then return
  let some t ← typeOf sc (.place p) | return
  for c in ← closuresOf t do
    let ps := (refs.lookup c).getD []
    modify fun st => { st with kept := st.kept ++ ps.map (c, ·) }

/-- The variable that the place `p` is a part of. -/
def rootOf : Place → Name
  | .var x => x
  | .field p _ | .index p _ | .transferred p => rootOf p
  | .deref .. => ""

/-- A use of each of the places, in the order in which values die that are last
used at one point: the function's own `var` parameters, the last one first,
then the others, the last made first
(`tests/sweep/destruction/README.md`, point 3). -/
def usesAt (sc : Scope) (places : List Place) : List Stmt :=
  let rank (p : Place) : Nat :=
    let x := rootOf p
    let own := sc.within.params.findIdx fun a => a.name == x && a.conv == .owned
    if own < sc.within.params.length then sc.within.params.length - own
    else sc.within.params.length + 1 + sc.names.findIdx (·.1 == x)
  (places.eraseDups.mergeSort fun p q => rank p ≤ rank q).map fun p => .discard (.place p)

/-- The arguments that a call of the method `m` of the value at the place `p` passes
beside the written ones. A call of the value itself is one of `__call__`. Each of
several such methods takes the same for the closures in its receiver. -/
def valueArgs (sc : Scope) (p : Place) (m : Name := "__call__") : M (List Expr) := do
  let st ← get
  if st.refs.isEmpty then return []
  match ← typeOf sc (.place p) with
  | some (.struct s) =>
    let key := heldStruct s ++ "." ++ m
    hiddenArgs (if (st.passes.lookup key).isSome then key else ((st.passes.map (·.1)).find? (baseName · == key)).getD key)
  | _ => pure []

end MojoGrimoire.Comptime
