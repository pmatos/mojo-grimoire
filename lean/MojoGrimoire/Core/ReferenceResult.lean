import MojoGrimoire.Core.Tuple

/-!
The result of a function type that is a reference, `def(mut s: S) thin -> ref [s.n] Int`
(#934).

A type has no place for the origin of such a result, so the result is read as the
application of a hidden generic type, named by the origin, to the type of
the value. Two origins are the same when they name the same parts of the same
parameters, whatever the parameters are called (`resultByPosition`).
-/

namespace MojoGrimoire.Core

/-- What the names of the hidden generic types start with that stand for references. -/
def referenceMark : Name := "ref "

/-- The place `p` in the origin of a function type's result: an index says nothing there, since each leads to an
element of the list. A text stays, since it leads to none. -/
def OriginPart.anyIndex (p : OriginPart) : OriginPart :=
  { p with steps := p.steps.map fun
    | .indexBy .text => .indexBy .text
    | .indexBy _ => .index
    | s => s }

/-- The result of a function type that is a reference into the places `os`, whichever the elements
are (`OriginPart.anyIndex`), to a value of the type `t`. -/
def referenceResult (os : List OriginPart) (t : Ty) : Ty :=
  appliedTy (referenceMark ++ "&".intercalate (os.map (heldPart ·.anyIndex))) [t]

/-- The places that the name `g` of a hidden generic type holds (`referenceResult`). -/
def referencePlaces? (g : Name) : Option (List OriginPart) :=
  if g.startsWith referenceMark then ((g.drop referenceMark.length).toString.splitOn "&").mapM heldPart? else none

/-- The places and the type of the value of the result `t` of a function type, if it is
a reference (`referenceResult`). -/
def referenceResult? : Ty → Option (List OriginPart × Ty)
  | .fn (.cons _ _ t .nil) g _ => ((appliedGeneric? g).bind referencePlaces?).map (·, t)
  | _ => none

/-- The name of the parameter at the position `i`, in the origin of a result, where names
do not matter. -/
def positionName (i : Nat) : Name := s!"${i}"

/-- The result `r` of a function type with the parameters named `xs`, whose origin names them by
their positions, in one order. -/
def resultByPosition (xs : List Name) (r : Ty) : Ty :=
  match referenceResult? r with
  | none => r
  | some (os, t) =>
    referenceResult (PointerOrigin.of (os.map fun o =>
      { o with root := (xs.idxOf? o.root).elim o.root positionName })).places t

/-- Whether a function with the result `r` can be called where one with the result `u` is
expected, both by the positions of the parameters (`resultByPosition`): a reference stands for one
into more places, and for the value that it names. An element of a list is no part of the list here. -/
def resultConverts (r u : Ty) : Bool :=
  r == u || match referenceResult? r, referenceResult? u with
  | some (os, t), some (ps, t') => t == t' && os.all fun o => ps.any o.within
  | some (_, t), none => t == u
  | none, _ => false

/-- Whether a reference `r` that a function with parameters of the conventions `cs` returns points only into
parameters that are passed as in a function with those of `ds`, which returns the reference `u`, both by the
positions of the parameters (`resultByPosition`). A parameter that is only read stands for a `ref` one too. -/
def rootsConvert (cs ds : List Conv) (r u : Ty) : Bool :=
  match referenceResult? r, referenceResult? u with
  | some (os, _), some _ => (cs.zip ds).zipIdx.all fun ((c, d), i) =>
    c == d || c == .read && d == .ref || !os.any (·.root == positionName i)
  | _, _ => true

/-- Whether a parameter of the type `t` leaves open whether what it is given may change, as `Span[T, _]` and
`Pointer[T, _]` do, and what holds one. A `StringSpan` never changes its text. -/
def leavesChange : Ty → Bool
  | .struct s => (heldParts s).2.any (·.1 matches .inferred | .same _)
  | .listIter u (.view .inferred) => u != .struct "$text"
  | .listIter _ (.pointer k _) | .listIter _ (.held k _) => (k matches .inferred | .same _)
  | .list t | .array t _ => leavesChange t
  | _ => false

/-- Whether `t` is the type of functions with a `ref` parameter, or with one that `leavesChange`. It has a hidden
parameter in brackets, the origin of the argument, so no value of a program that runs has it (#934). -/
def takesReference : Ty → Bool
  | .fn ps _ _ => ps.toList.any fun p => p.2.1 == .ref || leavesChange p.2.2
  | _ => false

end MojoGrimoire.Core
