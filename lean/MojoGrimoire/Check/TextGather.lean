import MojoGrimoire.Check.TextPieces

/-!
Lists of views that a comprehension fills, and what is in one (#1820).

`[c for c in s.codepoint_slices()]` starts from a list without elements, to
which each round adds a view. The list shows what `s` holds, also while it is
empty, so it is made from the text that all its views are taken from.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What the views of a list are taken from: one `text`, the `texts` of a
list, or what a list of `views` shows. -/
inductive ViewSource where
  | text
  | texts
  | views
  deriving BEq

/-- An operation on a list of views that a comprehension fills: it starts
`empty`, as a list of views of the given source, each round `put`s one view at
its end, and the comprehension gives the list that was `made`. `v in views` asks
whether the list `has` a view that shows the same text. -/
inductive GatherOp where
  | empty (source : ViewSource)
  | put
  | made
  | has
  deriving BEq

/-- The method name of the operation. No program can write it. -/
def GatherOp.method : GatherOp → Name
  | .empty .text => "$noViews"
  | .empty .texts => "$noViews.texts"
  | .empty .views => "$noViews.views"
  | .put => "$putView"
  | .made => "$viewsMade"
  | .has => "$hasView"

/-- The operation of the method name `m` (`GatherOp.method`). -/
def GatherOp.ofMethod (m : Name) : Option GatherOp :=
  [.empty .text, .empty .texts, .empty .views, .put, .made, .has].find? (·.method == m)

/-- The source of the views that are taken from a value of the type `t`. -/
def ViewSource.ofTy? (t : Ty) : Option ViewSource :=
  if t == .string || isTextSpan t then some .text
  else if t == .list .string then some .texts
  else if t == .list textSpan then some .views
  else none

/-- The type of what the views are taken from. -/
def ViewSource.ty : ViewSource → Ty
  | .text => .string
  | .texts => .list .string
  | .views => .list textSpan

/-- The parameters of the operation and its result, and whether that shows what
the first of them does. -/
def GatherOp.params : GatherOp → List Param × Ty × Bool
  | .empty s => ([⟨.read, "self", s.ty⟩], .list textSpan, true)
  | .put => ([⟨.ref, "self", .list textSpan⟩, ⟨.ref, "value", textSpan⟩], .noneType, false)
  | .has => ([⟨.read, "self", .list textSpan⟩, ⟨.read, "value", textSpan⟩], .bool, false)
  | .made => ([⟨.read, "self", .list textSpan⟩], .list textSpan, true)

end MojoGrimoire.Check
