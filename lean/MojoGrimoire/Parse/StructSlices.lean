import MojoGrimoire.Parse.AllocationCalls
import MojoGrimoire.Parse.PointerInfer
import MojoGrimoire.Parse.ForeignTexts
import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.SliceTypes
import MojoGrimoire.Parse.Slices

/-!
Slices that a `Slice` stands for (#1225): the slice `p[a:b:c]` of a struct,
which calls its getter or its setter with one, and a list indexed by one,
`xs[s]`, which is a strided slice with the parts that it holds.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a slice of a value of type `t` calls a getter or a setter `m` of
its struct: one that takes a `Slice`, or no argument but the receiver, for a
call that has too many. A slice that fits no other parameter is outside the
subset. -/
def takesSlice (prog : Program) (t : Option Ty) (m : Name) : Option Name := do
  let .struct s ← t | none
  guard ((rangeType? (.struct s)).isNone && !isTupleName s)
  let (_, fd) ← declaredMethod prog t m
  let prms := fd.params.filter (·.conv != .out)
  guard (prms.length == 1 || prms[1]?.any (·.ty == sliceTy))
  return s

/-- The slice whose parts a `Slice` holds. -/
def heldSlice : Slice := ⟨.optional, .optional, .optional⟩

/-- The parts that the `Slice` at the place `s` holds. -/
def heldParts (s : Place) : List Expr := ["start", "end", "step"].map fun f => .place (.field s f)

/-- The strided slice of the list `p` of type `t` that the inferred `Slice`
`r` stands for, when `r` is a variable or a new `Slice`. -/
def slicedBy (p : Place) (t : Option Ty) (r : Expr × Option Ty) : Option (Expr × Option Ty) := do
  guard (r.2 == some sliceTy)
  let parts ← match r.1 with
    | .place s => some (heldParts s)
    | .call f ps => if f == sliceTyName then some ps else none
    | _ => none
  return (.method p heldSlice.name parts, t)

/-- Whether some part of a slice, inferred as one of `ps`, is neither
omitted, an `Int`, an `Optional[Int]` nor a literal. The error of a slice of
a struct with such a part has no class yet, so it is outside the subset. -/
def unfitParts (ps : List (Expr × Option Ty)) : Bool :=
  ps.any fun (e, t) => !(e matches .list .unknown _) &&
    t.any fun t => t != .int && t != .noneType && t != slicePartTy

/-- The slice `m` of the place `p` of type `t`, with its written parts
inferred as `typed`, as the call of the getter of a struct, or the call
`p.__getitem__(s)` of a list with a `Slice`. -/
def TyEnv.structSlice (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name)
    (typed : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  if let some r := foreignMethod prog p t m typed then return env.settle prog r
  if let some e := memoryView prog p t m then
    if typed.get.isEmpty then return env.settle prog (e, some (.listIter .unknown (.pointer .changing .open)))
  if m == "__getitem__" && t matches some (.list _) then
    let [r] := typed.get | none
    return ← slicedBy p t r
  let s ← sliceOf m
  let x ← takesSlice prog t "__getitem__" <|> takesSlice prog t "__setitem__"
  guard (!unfitParts typed.get)
  let part ← sliceCreation prog sliceMaker
    (Thunk.mk fun _ => sliceArgs (.call noneCall [], some .noneType) s typed.get)
  if (declaredMethod prog t "__getitem__").isNone then return (.place (.index p part.1), none)
  return env.elementCall prog x "__getitem__" (.place p) (Thunk.mk fun _ => [part]) fun _ => [part.1]

/-- The element `p[i]` of a list of type `t` at the index `i`, inferred by
`infer`, when that is a `Slice` (`slicedBy`). -/
def TyEnv.listSlice (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (i : Expr)
    (infer : Unit → Expr × Option Ty) : Option (Expr × Option Ty) := do
  let some (.list _) := t | none
  guard (i matches .call "Slice" _ | .call "slice" _ || env.leafTy prog i == some sliceTy)
  slicedBy p t (infer ())

/-- The write `s` to a slice, plain or augmented, once `infer` gives the type
of what is sliced: a write to the element of a struct that the `Slice` names,
or a call that the checker only rejects. The compiler does not look at the
value of the second. -/
def sliceWrite (prog : Program) (env : TyEnv) (infer : Expr → Expr × Option Ty) (s : Stmt) : Option Stmt :=
  let target := fun (e : Expr) (write : Place → Stmt) => match e with
    | .method p m args => (sliceOf m).bind fun parts =>
      match (infer (.place p)).2 with
      | some (.struct x) =>
        let has := fun m => (declaredMethod prog (some (.struct x)) m).isSome
        let takes := fun m => (takesSlice prog (some (.struct x)) m).isSome
        if (has "__getitem__" || has "__setitem__") && !(takes "__getitem__" || takes "__setitem__") ||
            unfitParts (args.map infer) then none
        else some (write (.index p (.call sliceMaker (sliceArgs (.place (.var "None")) parts args))))
      | _ => some (.expr (.method p parts.storeName args))
    | _ => none
  let held := fun (p : Place) (i : Expr) =>
    match env.listSlice prog p (infer (.place p)).2 i fun _ => infer i with
    | some (.method p _ parts, _) => some (Stmt.expr (.method p heldSlice.storeName parts))
    | _ => none
  match s with
  | .assign (.index p i) _ => held p i
  | .assign (.deref _ e) rhs => target e (.assign · rhs)
  | .expr (.call f [.place (.index p i), _]) => if augOps.any (·.1 == f) then held p i else none
  | .expr (.call f [.place (.deref _ e), rhs]) =>
    if augOps.any (·.1 == f) then target e fun q => .expr (.call f [.place q, rhs]) else none
  | _ => none

end MojoGrimoire.Parse
