import MojoGrimoire.Core.Syntax

/-!
The text of `sort` (#1824), in the language itself.

`L` stands for the type of the list or array. A sort by a function has that
function as one more parameter, `before`, of the type `Order`. The elements only move: `_move_at` is the move
of one element, seen where its type has a move initializer of its own, and
`_swap_at` exchanges two places. So an element that is out of the list
while others move up is, in this text, the one that steps down past them.
-/

namespace MojoGrimoire.Parse

/-- `sort` of a whole list or array. -/
def sortSource (params args : String) : String := s!"
def F(ref xs: L{params}):
    Part(xs, 0, len(xs){args})
"

/-- The exchange of the elements at `i` and `j`, by three moves. -/
def sortSwapSource : String := "
def F(ref xs: L, i: Int, j: Int):
    if i == j:
        return
    xs._move_at(i)
    xs._move_at(j)
    xs._move_at(i)
    xs._swap_at(i, j)
"

/-- Whether the element at `i` goes before the one at `j`: by `<`, or by the
function `before` when `byFunction` holds. -/
def sortLessSource (byFunction : Bool) : String :=
  if byFunction then "
def F(xs: L, i: Int, j: Int, before: Order) -> Bool:
    return before(xs[i], xs[j])
" else "
def F(xs: L, i: Int, j: Int) -> Bool:
    return xs[i] < xs[j]
"

/-- The sort of the elements from `start` up to `end`, which is not
included: a quicksort of parts of 32 elements or more, whose pivot stands
at `lo`, and an insertion sort of what is left. -/
def sortPartSource (params args : String) : String := s!"
def F(ref xs: L, start: Int, end: Int{params}):
    var lo = start
    while end - lo >= 32:
        var mid = lo + (end - lo) // 2
        var last = end - 1
        if not Less(xs, mid, lo{args}):
            Swap(xs, mid, lo)
        if not Less(xs, lo, last{args}):
            Swap(xs, lo, last)
        if not Less(xs, mid, lo{args}):
            Swap(xs, mid, lo)
        var i = lo + 1
        var j = last
        if lo > 0 and not Less(xs, lo - 1, lo{args}):
            while True:
                while i < j and not Less(xs, lo, i{args}):
                    i += 1
                while Less(xs, lo, j{args}):
                    j -= 1
                if i >= j:
                    break
                Swap(xs, i, j)
                i += 1
                j -= 1
            Swap(xs, i - 1, lo)
        else:
            while True:
                while Less(xs, i, lo{args}):
                    i += 1
                while i < j and not Less(xs, j, lo{args}):
                    j -= 1
                if i >= j:
                    break
                Swap(xs, i, j)
                i += 1
                j -= 1
            Swap(xs, i - 1, lo)
            Part(xs, lo, i - 1{args})
        lo = i
    var next = lo + 1
    while next < end:
        var hole = next
        xs._move_at(hole)
        while hole > lo and Less(xs, hole, hole - 1{args}):
            xs._move_at(hole - 1)
            xs._swap_at(hole, hole - 1)
            hole -= 1
        xs._move_at(hole)
        next += 1
"

/-- The text of the function `g`, `sort` or one that it calls, for a list that
a function orders when `byFunction` holds, if it is one of them. -/
def sortFunction? (g : Core.Name) (byFunction : Bool) : Option String :=
  let (params, args) := if byFunction then (", before: Order", ", before") else ("", "")
  [("sort", sortSource params args), ("sort_part", sortPartSource params args),
    ("sort_less", sortLessSource byFunction), ("sort_swap", sortSwapSource)].lookup g

end MojoGrimoire.Parse
