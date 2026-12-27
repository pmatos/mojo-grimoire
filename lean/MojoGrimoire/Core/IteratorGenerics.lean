import MojoGrimoire.Core.Syntax

/-!
The names of the generic types of iterators (#1825,
`MojoGrimoire.Parse.iteratorDecl`), which no program can write.
-/

namespace MojoGrimoire.Core

/-- The generic types of the iterators that a variable holds (#1825), and those of
the ranges that they hold, with the number of their arguments; `_ZipIterator`
takes any number. -/
def iteratorGenerics : List (Name × Nat) :=
  [("_ListIter", 1), ("_ReversedIter", 1), ("_OwnedIter", 1), ("_Enumerate", 1), ("_ZipIterator", 0), ("_MapIterator", 2),
   ("_FilterIterator", 2), ("_TakeIterator", 1), ("_DropIterator", 1), ("_TakeWhileIterator", 2), ("_DropWhileIterator", 2),
   ("_CycleIterator", 1), ("_CountIterator", 0), ("_RepeatIterator", 1), ("_ProductIterator", 2), ("_FlatIterator", 1),
   ("_KeyIter", 1), ("_ValueIter", 1), ("_EntryIter", 1), ("_ReversedKeyIter", 1), ("_ReversedValueIter", 1),
   ("_ReversedEntryIter", 1), ("_TakeEntryIter", 1), ("_OwnedKeyIter", 1), ("_OptionalIter", 1), ("_OwnedOptionalIter", 1), ("_ReversedRange", 1),
   ("_CodepointSliceIter", 1), ("_ReversedCodepointSliceIter", 1), ("_GraphemeSliceIter", 1), ("_ReversedGraphemeSliceIter", 1),
   ("_CodepointsIter", 1), ("_BytesIter", 1), ("_GraphemeIndicesIter", 1),
   ("_ZeroStartingRange", 1), ("_SequentialRange", 1), ("_StridedRange", 1)]

end MojoGrimoire.Core
