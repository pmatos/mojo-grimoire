import MojoGrimoire.Check.LibraryNames
import MojoGrimoire.Check.TypeMembers
import MojoGrimoire.Comptime.GivenTraits
import MojoGrimoire.Comptime.Parameters
import MojoGrimoire.Comptime.TraitDefaults

/-!
What looks up a member of a struct (#2503): the read or the call of one, an operator, a value made of
the type, a move, a condition, a `with` and a subscript. The first one in a body checks the heads of the
extensions that the body sees (`noteLookup`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type whose member the last part of the place `p` is. -/
def lookedUp (r : Reader) (sc : Scope) : Place → M Unit
  | .field q _ | .index q _ | .transferred q => do
    lookedUp r sc q
    noteLookup r sc (← receiverTy r sc q)
  | _ => pure ()

/-- The type that the place `p` names, a type of the library with its arguments included. -/
def namedAt? (r : Reader) (sc : Scope) (p : Place) : M (Option Ty) := do
  match ← r.known sc p, p with
  | some (.type t), _ => return some t
  | none, .var x =>
    if (sc.names.lookup (((nameParts x).map (·.1)).getD x)).isSome then return none
    if let some t := preludeType? x then return some t
    if let some v := VectorTy.ofName? x then return some v.ty
    let some (h, [.brackets args]) := nameParts x | return none
    if (libraryParams? (← get).source h).isNone || args.any isOpen then return none
    return some (← r.ty sc (.struct x))
  | _, _ => return none

/-- Whether the expression `e` is a literal that an initializer of the type `t` of the library turns into a value: a
number, a text or a list. `True` is a `Bool` itself. -/
def convertsLiteral (e : Expr) (t : Ty) : Bool :=
  match e, t with
  | .int _, .num _ | .num _, .num _ | .unary .neg (.int _), .num _ | .unary .neg (.num _), .num _ | .str _, .string => true
  | .list _ _, .list _ | .listInit _ _, .list _ => true
  | _, _ => false

/-- Notes the lookup of an initializer that turns the value `e` into one of the type `want`. -/
def noteConversion (r : Reader) (sc : Scope) (want : Ty) (e : Expr) : M Unit := do
  if let .struct s := want then
    if (← get).givenTo s |>.isEmpty then return
    if let some t ← typeOf sc e then if t != want && t != .unknown then noteLookup r sc (some want)
  else
    let made ← if want == .unknown then typeOf sc e else pure none
    let want := made.getD want
    if convertsLiteral e want then noteLookup r sc (some want)

/-- Refuses the implicit copy that a use of the value `e` as another one makes, where the body does not see yet that an
extension makes the values of its type `ImplicitlyCopyable`. -/
def refuseCopy (sc : Scope) (e : Expr) : M Unit := do
  let .place _ := e | return
  let st ← get
  let some (.struct s) ← typeOf sc e | return
  if (st.givenTo s).any (·.traits.contains "ImplicitlyCopyable") && !st.meetsHere (.struct s) "ImplicitlyCopyable" then
    addError (CheckError.implicitCopy (.struct s))

/-- The type `t`, unless it is a dictionary or a set whose keys have what this takes only from an extension that the
body does not see yet. -/
def refuseKeys (sc : Scope) (t : Ty) : M Ty := do
  let st ← get
  if st.givers.isEmpty || !st.checking then return t
  let some target := st.libraryTarget? t | return t
  unless ["Dict", "Set", "Counter"].contains target do return t
  for (_, m) in ((valuesOf st target t).getD []).take 1 do
    if let .type u@(.struct s) := m then
      if !(st.givenTo s).isEmpty && !["Equatable", "Hashable"].all (st.meetsHere u ·) then
        reject sc (.typeMismatch (.struct "KeyElement") u)
  return t

/-- Refuses the implicit copies that the call of a function with the parameters `ps` makes of the arguments `args`. -/
def refuseCopies (sc : Scope) (ps : List Param) (args : List Expr) : M Unit := do
  for (p, a) in ps.zip args do if p.conv == .owned then refuseCopy sc a

/-- Notes the lookups of the expression `e` itself, not those of its operands. -/
def noteLookups (r : Reader) (sc : Scope) (e : Expr) : M Unit := do
  if (← get).givers.isEmpty || !(← get).checking then return
  match e with
  | .method p m args => do
    lookedUp r sc p
    let t ← receiverTy r sc p
    noteLookup r sc t
    if let some (.struct s) := t then
      if let some [fd] := (findStruct (← get).out s).map (·.methods.filter (baseName ·.name == m)) then
        refuseCopies sc (fd.params.drop (fd.params.length - args.length)) args
  | .place p | .transfer p => lookedUp r sc p
  | .copy p => do
    lookedUp r sc p
    noteLookup r sc (← typeOf sc (.place p))
  | .callValue _ c _ => do
    if let .place p := c then lookedUp r sc p
    noteLookup r sc (← typeOf sc c)
  | .call "$enter" (m :: _) => noteLookup r sc (← typeOf sc m)
  | .call f args => do
    if let some t ← namedAt? r sc (.var f) then
      noteLookup r sc (some t)
      if let .struct s := t then
        let source := (← get).source
        for sd in source.structs.filter (·.name == s) do for t in madeFrom source sd do noteLookup r sc (some t)
    else if (sc.names.lookup f).any (·.isVariable) then lookedUp r sc (.field (.var f) "__call__")
    else if (augOps.lookup f).isSome || f == inCall || f == notInCall then
      let subject := if (augOps.lookup f).isSome then args.head? else args[1]?
      if let some a := subject then noteLookup r sc (← typeOf sc a)
    else if (sc.names.lookup f).isNone && (← get).extended.contains f then noteLookup r sc (some (.struct f))
    if let some fd := (← get).out.funs.find? (·.name == f) then
      for (p, a) in fd.params.zip args do noteConversion r sc p.ty a
      refuseCopies sc fd.params args
  | .unary _ a => noteLookup r sc (← typeOf sc a)
  | .binary _ a b => do
    noteLookup r sc (← typeOf sc a)
    noteLookup r sc (← typeOf sc b)
  | _ => pure ()

/-- Notes the lookups of the statement `s` itself, not those of its expressions. -/
def noteStatement (r : Reader) (sc : Scope) (s : Stmt) : M Unit := do
  if (← get).givers.isEmpty || !(← get).checking then return
  let condition : Expr → Expr
    | .call "$at" [_, c] => c
    | c => c
  match s with
  | .decl _ t (some e) => do
    if e matches .transfer _ then noteLookup r sc (← typeOf sc e)
    noteConversion r sc (← r.ty sc t) e
    refuseCopy sc e
  | .ifElse e _ _ | .whileLoop e _ => do
    -- A `Bool` is a condition as it is.
    let t ← typeOf sc (condition e)
    if t != some .bool then noteLookup r sc t
  | .assign p e => do
    lookedUp r sc p
    if e matches .transfer _ then noteLookup r sc (← typeOf sc (.place p))
    refuseCopy sc e
  | .ret (some e) => do
    noteConversion r sc sc.within.result e
    if sc.within.originNames.isEmpty then refuseCopy sc e
  | _ => pure ()

/-- The error of the call `e` in a method of an extension, where the struct has a condition: that method does not
know that it holds for its own `Self`. -/
def refuseUnproven (r : Reader) (sc : Scope) (e : Expr) : M (Option Expr) := do
  let s := (← get).unproven
  if s.isEmpty then return none
  let refused (t : Option Ty) (m : Name) : M (Option Expr) := do
    if t == some (.struct s) then some <$> erroneous sc (.unprovenConstraint m) else pure none
  match e with
  | .method p m _ | .callValue _ (.place (.field p m)) _ | .callValue _ (.place (.index (.field p m) _)) _ => refused (← receiverTy r sc p) m
  | .call f _ => match ← r.known sc (.var f) with
    | some (.type t) => refused (some t) "__init__"
    | _ => pure none
  | _ => pure none

end MojoGrimoire.Comptime
