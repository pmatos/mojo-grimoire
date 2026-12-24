import MojoGrimoire.Check.Places
import MojoGrimoire.Core.Conditional

/-!
A reference returned through a `var` parameter that the callee's origin
names (#888). The call consumes the argument, so the reference points into
a value that is gone once the call returns: into the place `p` of a
transfer `p^`, which a later assignment initializes again, or into a
temporary that nothing names again. Binding it with `ref`, or calling the
function as a statement, uses nothing; any other use is
`uninitializedUse`, as is a use of the binding while `p` is uninitialized.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- Whether the origin of the signature `sig` names a parameter passed
`var`, its receiver included. -/
def Signature.ownedOrigin (sig : Signature) : Bool :=
  sig.allParams.any fun prm => prm.conv == .owned && sig.originNames.contains prm.name

/-- A signature with no origin names no parameter passed `var` in it. -/
theorem Signature.ownedOrigin_none {sig : Signature} (none : sig.origin = Option.none) :
    sig.ownedOrigin = false := by
  simp [Signature.ownedOrigin, Signature.originNames, originRoots, none]

/-- Whether a call of signature `sig` returns a reference that stays live
once it returns: its origin names no parameter passed `var`. -/
def Signature.liveRef (sig : Signature) : Bool :=
  sig.origin.isSome && !sig.ownedOrigin

/-- A live reference has an origin that names no parameter passed `var`. -/
theorem Signature.liveRef_parts {sig : Signature} (live : sig.liveRef = true) :
    sig.origin.isSome = true ∧ sig.ownedOrigin = false := by
  simpa [Signature.liveRef] using live

/-- What each argument among `args` passed to a parameter among `params`
passed `var` that the origin `os` names gives the reference the call
returns: the place `p` of a transfer `p^`, or nothing for a temporary. -/
def ownedArgs (os : List Name) : List Param → List Expr → List (Option Place)
  | prm :: prms, a :: args =>
    let rest := ownedArgs os prms args
    if prm.conv == .owned && os.contains prm.name then
      (match a with | .transfer p => some p | _ => none) :: rest
    else rest
  | _, _ => []

/-- Whether a call of signature `sig` with the arguments `args` passes a
temporary to a parameter passed `var` that its origin names. The
temporary ends at the return, before any use of the result (#1043). -/
def ownedTemp (sig : Signature) (args : List Expr) : Bool :=
  (ownedArgs sig.originNames sig.params args).any (·.isNone)

/-- The error of a use of the reference that a call of signature `sig`
with the arguments `args` returns, when its origin names a parameter
passed `var`: the place that the first such argument transfers is
uninitialized, and so is a temporary. -/
def deadUse (sig : Signature) (args : List Expr) : CheckError :=
  .uninitializedUse (((ownedArgs sig.originNames sig.params args).findSome? id).getD
    (.var "(expression temporary)"))

/-- Rejects a call whose receiver, passed `var` to a `self` that the
origin of `sig` names, is a copy, which is a temporary (`deadUse`). -/
def copiedReceiver (sig : Signature) (self : Param) (args : List Expr) : CheckM Unit :=
  if self.conv == .owned && sig.originNames.contains self.name then flowThrow (deadUse sig args)
  else pure ()

/-- A `var self` takes a copy unless the receiver is transferred.
A copy of a list element has no dependence on it after the call. -/
def receiverByCopy (p : Place) (self : Param) : Bool :=
  self.conv == .owned && (consumedReceiver self.conv p).isNone

/-- A reference whose origin includes a temporary that the call itself
consumes. A copied receiver is such a temporary too. -/
def consumedTemp (prog : Program) : Expr → CheckM Bool
  | .call f args => do
    if (← findVar f).isSome then return false
    pure ((callSig prog f).toOption.any fun sig => ownedTemp sig args)
  | .method p m args => do
    let sig ← tryCatch (do pure (methodSig prog (← placeTy prog p) m args.length).toOption)
      fun _ => pure none
    pure (sig.any fun sig => ownedTemp sig args || sig.self.any fun self =>
      sig.originNames.contains self.name && receiverByCopy p self)
  | .withDrops e _ _ _ => consumedTemp prog e
  | _ => pure false

/-- Keep a consumed temporary as an uninitialized origin of the binding.
Its private root is distinct from the caller's variables and from the
numbered temporaries of borrowed arguments. A later binding takes over
this same root. -/
def bindOrigins (x : Name) (t : Ty) (origins : List Place) (shapes : List Shape) (m tmp dead : Bool)
    (vars : List VarState) : List VarState :=
  let slot := "(expression temporary)" ++ x
  let os := if dead then .var slot :: origins else origins
  let ss := if dead then (slot, []) :: shapes else shapes
  let rest := if dead then ⟨slot, t, .readOnly, [[]], [], [], [], []⟩ :: vars else vars
  ⟨x, t, .alias os ss m tmp, [], [], [], [], []⟩ :: rest

/-- The error of a use of what the expression `e` returns, if it is a call
whose callee's origin names a parameter passed `var` (`deadUse`). -/
def deadCall (prog : Program) : Expr → CheckM (Option CheckError)
  | .call f args => do
    if (← findVar f).isSome then return none
    pure ((callSig prog f).toOption.bind fun sig =>
      if sig.ownedOrigin then some (deadUse sig args) else none)
  | .method p m args => do
    let sig ← tryCatch (do pure (methodSig prog (← placeTy prog p) m args.length).toOption)
      fun _ => pure none
    pure (sig.bind fun sig => if sig.ownedOrigin then some (deadUse sig args) else none)
  | .withDrops e _ _ _ => deadCall prog e
  | _ => pure none

/-- Rejects a use of the value of `e` that reads what a call consumed
(`deadCall`). -/
def deadValue (prog : Program) (e : Expr) : CheckM Unit := do
  if let some err ← deadCall prog e then flowThrow err

/-- Whether `e`, under any releases around it, is a call or a method call. -/
def callCore : Expr → Bool
  | .call .. | .method .. => true
  | .withDrops e _ _ _ => callCore e
  | _ => false

/-- An expression that is no call, under any releases, uses no reference
that a call returns (`deadCall`). -/
theorem deadCall_of_core (prog : Program) : (e : Expr) → callCore e = false →
    deadCall prog e = pure none
  | .call .., h | .method .., h => by simp [callCore] at h
  | .funRef _, _ | .callValue .., _ => rfl
  | .withDrops e _ _ _, h => by rw [deadCall]; exact deadCall_of_core prog e h
  | .int _, _ | .num _, _ | .bool _, _ | .str _, _ | .place _, _ | .transfer _, _
  | .copy _, _ => rfl
  | .unary .., _ | .binary .., _ | .list .., _ | .listInit .., _ | .temp .., _ => rfl

/-- Whether a reference that a callee returns through a parameter of
convention `c` may be changed, when its argument `m` may be: a `mut` or
`var` parameter gives a mutable reference, a `ref` parameter one as mutable
as its argument, and a `read` parameter an immutable one. -/
def passOn (c : Conv) (m : Bool) : Bool :=
  match c with
  | .mutable | .owned => true
  | .ref => m
  | _ => false

/-- `passOn` for the parameter `prm` (`fixedParam`). -/
def _root_.MojoGrimoire.Core.Param.passOn (prm : Param) (m : Bool) : Bool :=
  Check.passOn prm.conv m && prm.name != fixedParam

end MojoGrimoire.Check
