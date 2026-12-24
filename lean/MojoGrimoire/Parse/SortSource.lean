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
            var apart = True
            while apart:
                while i < j and not Less(xs, lo, i{args}):
                    i += 1
                while Less(xs, lo, j{args}):
                    j -= 1
                apart = i < j
                if apart:
                    Swap(xs, i, j)
                    i += 1
                    j -= 1
            Swap(xs, i - 1, lo)
        else:
            var apart = True
            while apart:
                while Less(xs, i, lo{args}):
                    i += 1
                while i < j and not Less(xs, j, lo{args}):
                    j -= 1
                apart = i < j
                if apart:
                    Swap(xs, i, j)
                    i += 1
                    j -= 1
            Swap(xs, i - 1, lo)
            Part(xs, lo, i - 1{args})
        lo = i
    Insert(xs, lo, end{args})
"

/-- The insertion sort of the elements from `lo` up to `end`, which is not
included. -/
def sortInsertSource (params args : String) : String := s!"
def F(ref xs: L, lo: Int, end: Int{params}):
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

/-- `sort` of a whole list or array that keeps equal elements in order: runs
of 32 elements by insertion, which are then merged two by two. -/
def sortStableSource (params args : String) : String := s!"
def F(ref xs: L{params}):
    var start = 0
    while start < len(xs):
        Insert(xs, start, min(start + 32, len(xs)){args})
        start += 32
    var width = 32
    while width < len(xs):
        start = 0
        while start + width < len(xs):
            Merge(xs, start, start + width, min(start + 2 * width, len(xs)){args})
            start += 2 * width
        width *= 2
"

/-- The merge of two sorted runs, from `start` up to `middle` and from there
up to `end`. Every element moves out in the order that they end in, and then
moves back. `order` holds the place of each: the last loop puts them there. -/
def sortMergeSource (params args : String) : String := s!"
def F(ref xs: L, start: Int, middle: Int, end: Int{params}):
    var order: List[Int] = []
    var i = start
    var j = middle
    while i < middle and j < end:
        if Less(xs, j, i{args}):
            order.append(j)
            j += 1
        else:
            order.append(i)
            i += 1
        xs._move_at(order[len(order) - 1])
    while i < middle:
        xs._move_at(i)
        order.append(i)
        i += 1
    while j < end:
        xs._move_at(j)
        order.append(j)
        j += 1
    for k in range(len(order)):
        xs._move_at(order[k])
    for k in range(len(order)):
        var place = order[k]
        while place < start + k:
            place = order[place - start]
        xs._swap_at(start + k, place)
"

/-- The text of the function `g`, `sort` or one that it calls, for a list that
a function orders when `byFunction` holds, if it is one of them. -/
def sortFunction? (g : Core.Name) (byFunction : Bool) : Option String :=
  let (params, args) := if byFunction then (", before: Order", ", before") else ("", "")
  [("sort", sortSource params args), ("sort_part", sortPartSource params args),
    ("sort_less", sortLessSource byFunction), ("sort_swap", sortSwapSource),
    ("sort_insert", sortInsertSource params args), ("sort_stable", sortStableSource params args),
    ("sort_merge", sortMergeSource params args)].lookup g

end MojoGrimoire.Parse
