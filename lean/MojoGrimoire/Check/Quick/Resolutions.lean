import MojoGrimoire.Check.Signature

/-!
What the callees of a program resolve to, as a run keeps it
(`MojoGrimoire.Check.Resolutions`): with hash tables, and with the overloads of
each name grouped once (`FunGroups`). The theorem lets the compiled code use
`quickResolvedInOrder` in place of `resolvedInOrder`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- `calleeResolution`, with the declarations of a free function from `groups`
and the resolutions of the methods from `resolved`. -/
def resolveCalleeBy (prog : Program) (groups : FunGroups) (resolved : Resolutions) (f : Name) :
    Except CheckError Unit :=
  if (calleeStruct prog f).isSome then pure () else
  match methodNamed prog f with
  | none => (groups.named prog (calleeName f)).forM (funResolution prog resolved.started)
  | some (s, m, _) => match (findStruct prog s).bind (findMethod · m) with
    | some fd => resolved.method prog (heldStruct s) fd
    | none => pure ()

/-- `resolvedInOrder`, for a run. -/
def quickResolvedInOrder (prog : Program) : Resolutions :=
  let started := startedInOrder prog
  let methods : Memo (Name × Name) (FunDecl × Option CheckError) :=
    .of (fun (s, fd) => (s, fd.name)) (fun (s, fd) => (fd, failure? (methodResolution prog started s fd)))
      (declaredMethods prog)
  let known : Resolutions := { started, methods := methods.tabled }
  let groups := FunGroups.of prog
  let callees : Memo Name (Option CheckError) :=
    .of id (fun f => failure? (resolveCalleeBy prog groups known f)) (declaredCallees prog)
  { known with callees := callees.tabled }

theorem resolveCalleeBy_eq (prog : Program) (f : Name) :
    resolveCalleeBy prog (.of prog) { resolvedInOrder prog with callees := {} } f =
      calleeResolution prog (startedInOrder prog) f := by
  have method (s : Name) (fd : FunDecl) :
      Resolutions.method { resolvedInOrder prog with callees := {} } prog s fd =
        methodResolution prog (startedInOrder prog) s fd := Resolutions.method_inOrder prog s fd
  simp only [resolveCalleeBy, calleeResolution, methodNamed_eq, FunGroups.named_eq, method]
  rfl

@[csimp] theorem resolvedInOrder_eq_quick : resolvedInOrder = quickResolvedInOrder := by
  funext prog
  have callee := fun f => resolveCalleeBy_eq prog f
  simp only [resolvedInOrder] at callee
  simp only [quickResolvedInOrder, resolvedInOrder, Memo.tabled_eq, callee]

end MojoGrimoire.Check
