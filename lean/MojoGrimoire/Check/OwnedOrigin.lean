import MojoGrimoire.Check.Places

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
  sig.allParams.any fun prm => prm.conv == .owned && (sig.origin.getD []).contains prm.name

/-- A signature with no origin names no parameter passed `var` in it. -/
theorem Signature.ownedOrigin_none {sig : Signature} (none : sig.origin = Option.none) :
    sig.ownedOrigin = false := by
  simp [Signature.ownedOrigin, none]

/-- Whether a call of signature `sig` returns a reference that stays live
once it returns: its origin names no parameter passed `var`. -/
def Signature.liveRef (sig : Signature) : Bool :=
  sig.origin.isSome && !sig.ownedOrigin

/-- A call of a method that returns a reference is not `__init__` on a
list. -/
theorem listInitElem_of_liveRef {prog : Program} {t : Ty} {m : Name} {n : Nat} {sig : Signature}
    (known : methodSig prog t m n = .ok sig) (live : sig.liveRef = true) : listInitElem t m = none := by
  unfold listInitElem
  split
  · simp [methodSig, listMethod, pure, Except.pure] at known
    subst known
    cases live
  · rfl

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
temporary to a parameter passed `var` that its origin names. The model
rejects any such call, as the compiler rejects any use of the reference it
returns (#888). -/
def ownedTemp (sig : Signature) (args : List Expr) : Bool :=
  (ownedArgs (sig.origin.getD []) sig.params args).any (·.isNone)

/-- The error of a use of the reference that a call of signature `sig`
with the arguments `args` returns, when its origin names a parameter
passed `var`: the place that the first such argument transfers is
uninitialized, and so is a temporary. -/
def deadUse (sig : Signature) (args : List Expr) : CheckError :=
  .uninitializedUse (((ownedArgs (sig.origin.getD []) sig.params args).findSome? id).getD
    (.var "(expression temporary)"))

/-- Rejects a call whose receiver, passed `var` to a `self` that the
origin of `sig` names, is a copy, which is a temporary (`deadUse`). -/
def copiedReceiver (sig : Signature) (self : Param) (args : List Expr) : CheckM Unit :=
  if self.conv == .owned && (sig.origin.getD []).contains self.name then flowThrow (deadUse sig args)
  else pure ()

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
  | .withDrops e _ _ _, h => by rw [deadCall]; exact deadCall_of_core prog e h
  | .int _, _ | .bool _, _ | .str _, _ | .place _, _ | .transfer _, _ | .copy _, _ => rfl
  | .unary .., _ | .binary .., _ | .list .., _ | .listInit .., _ | .temp .., _ => rfl

end MojoGrimoire.Check
