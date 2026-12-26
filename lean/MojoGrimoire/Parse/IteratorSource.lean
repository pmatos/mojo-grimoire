/-!
The texts of the iterators that a variable holds (#1825,
`MojoGrimoire.Parse.iteratorDecl`).

In each text `Walk` is the type of the iterator, `K` that of its elements, `I`
that of the iterator that it asks, and `TAKE` asks that one for its next
element. `STOP` says that nothing is left. An element moves as many times as
the compiler moves it, which the variables between show.
-/

namespace MojoGrimoire.Parse

/-- The text `source` of an iterator with two more initializers, which say what the
function that makes it does with the iterators it is given, once it has all
its arguments: the first moves them, that of the version that owns them, and the last copies them,
when `copied` says that it can. `values` names the types of those that walk an `Optional`, of a value
of the type `Of…`, and says whether they own it: the initializer between takes that value instead, and
makes the iterator itself. -/
def functionInits (copied : Bool) (values : List (String × Bool)) (source : String) : String :=
  let start := "    def __init__(out self, "
  match source.splitOn start with
  | [head, tail] =>
    match tail.splitOn "):\n" with
    | params :: rest =>
      let params := params.splitOn ", "
      let (body, after) := match ("):\n".intercalate rest).splitOn "\n\n" with
        | body :: after => (body, after)
        | [] => ("", [])
      let init (values : List (String × Bool)) (own : Bool) : String :=
        let part (p : String) : String × String := match p.splitOn ": " with
          | [x, t] => if !p.startsWith "var " then (p, "") else
            let x := (x.drop 4).toString
            let mode := if own then "var " else ""
            if (values.lookup t).isSome then
              (s!"{mode}given_{x}: Of{t}", s!"        var {x} = {t}(given_{x}{if own then "^" else ""})\n")
            else (s!"{mode}given_{x}: {t}", s!"        var {x} = given_{x}{if own then "^" else ".copy()"}\n")
          | _ => (p, "")
        start ++ ", ".intercalate (params.map (part · |>.1)) ++
          "):\n" ++ String.join (params.map (part · |>.2)) ++ body ++ "\n\n"
      let between := if values.isEmpty then "" else init values (values.any (·.2))
      "\n\n".intercalate ((head ++ init [] true ++ between ++ (if copied then init [] false else "") ++ start ++ ", ".intercalate params ++ "):\n" ++ body) :: after)
    | [] => source
  | _ => source

/-- What walks the list, the array or the view `items` by reference, up to the
length that it had at first. `PLACE` is the element before
`self.at`, and `ORIGIN` names one of them. -/
def listIterSource : String := "
struct Walk:
    var items: P
    var at: Int
    var size: Int

    def __init__(out self, items: P):
        self.items = items
        self.at = 0
        self.size = SIZE

    def _more(self) -> Bool:
        return self.at < self.size

    def __next__(mut self) raises Stop -> ref [ORIGIN] K:
        if self.at >= self.size:
            STOP
        self.at += 1
        return PLACE

    def _show(mut self) -> ref [ORIGIN] K:
        self.at += 1
        return PLACE
"

/-- What gives a copy of the next element of such an iterator. -/
def copiedIterElement : String := "
struct Walk:
    def _take(mut self) raises Stop -> K:
        if self.at >= self.size:
            STOP
        self.at += 1
        return PLACE.copy()
"

/-- What walks the elements of a list of its own. -/
def ownedIterSource : String := "
struct Walk:
    var items: P

    def __init__(out self, var items: P):
        self.items = items^

    def __next__(mut self) raises Stop -> K:
        if len(self.items) == 0:
            STOP
        return self.items._takeFirst()
"

/-- What takes the keys of a dictionary of its own, or the elements of such a
set. -/
def ownedKeySource : String := "
struct Walk:
    var items: P

    def __init__(out self, var items: P):
        self.items = items^

    def __next__(mut self) raises Stop -> K:
        if not self.items.__bool__():
            STOP
        return self.items._next()
"

/-- What takes the pairs out of the dictionary that `items` points to: from the place `at` of its
order on, in which those of removed pairs count (`MojoGrimoire.Core.HashTable.nextPlace`). -/
def takenEntrySource : String := "
struct Walk:
    var items: P
    var at: Int

    def __init__(out self, items: P):
        self.items = items
        self.at = 0

    def __next__(mut self) raises Stop -> K:
        if len(self.items[]._entries) == 0:
            STOP
        self.at = _tableNext(self.items[]._table, self.at)
        var i = _tablePlaced(self.items[]._table, self.at)
        if i < 0:
            STOP
        self.at += 1
        var taken = self.items[]._take(i)
        return taken^
"

/-- What gives the value of a copy of an optional value. -/
def optionalIterSource : String := "
struct Walk:
    var items: P

    def __init__(out self, items: P):
        var taken = items.copy()
        var moved = taken^
        self.items = moved^

    def __next__(mut self) raises Stop -> K:
        if not self.items.__bool__():
            STOP
        return self.items.take()
"

/-- What gives the value of an optional value of its own. -/
def ownedOptionalSource : String := "
struct Walk:
    var items: P

    def __init__(out self, var items: P):
        self.items = items^

    def __next__(mut self) raises Stop -> K:
        if not self.items.__bool__():
            STOP
        return self.items.take()
"

/-- What gives the elements of `range(start, end, step)` from the last one. The
fields say where it is, as those of a range do. -/
def reversedRangeSource : String := "
struct Walk:
    var start: K
    var end: K
    var step: K
    var _left: Int

    def __init__(out self, start: K, end: K, step: K):
        self._left = len(range(start, end, step))
        self.start = start + K(self._left - 1) * step
        self.end = start
        self.step = step

    def __len__(self) -> Int:
        return self._left

    def __getitem__(self, idx: Int) -> K:
        return self.end + K(self._left - 1 - idx) * self.step

    def __next__(mut self) raises Stop -> K:
        if self._left <= 0:
            STOP
        self._left -= 1
        self.start = self.end + K(self._left - 1) * self.step
        return self.end + K(self._left) * self.step
"

/-- What gives the elements of such a range of floating-point numbers. -/
def reversedFloatSource : String := "
struct Walk:
    var start: K
    var end: K
    var step: K
    var _left: Int

    def __init__(out self, start: K, end: K, step: K):
        self.start = start
        self.end = end
        self.step = step
        self._left = 0
        while (start + K(self._left) * step < end) if step > K(0) else (start + K(self._left) * step > end):
            self._left += 1

    def __len__(self) -> Int:
        return 0

    def __getitem__(self, idx: Int) -> K:
        return self.start + K(self._left - 1 - idx) * self.step

    def __next__(mut self) raises Stop -> K:
        if self._left <= 0:
            STOP
        self._left -= 1
        return self.start + K(self._left) * self.step
"

/-- What `enumerate` gives. -/
def enumerateIterSource : String := "
struct Walk:
    var inner: I
    var _count: Int

    def __init__(out self, var inner: I, count: Int):
        self.inner = inner^
        self._count = count

    def __next__(mut self) raises Stop -> K:
        var taken = TAKE
        var x = taken^
        self._count += 1
        return (self._count - 1, x^)
"

/-- What `map` gives. `ARG` is how the function takes an element. -/
def mapIterSource : String := "
struct Walk:
    var inner: I
    var function: F

    def __init__(out self, var inner: I, function: F):
        self.inner = inner^
        self.function = function

    def __next__(mut self) raises Stop -> K:
        var taken = TAKE
        var x = taken^
        return self.function(ARG)
"

/-- What `filter` gives. -/
def filterIterSource : String := "
struct Walk:
    var inner: I
    var function: F

    def __init__(out self, var inner: I, function: F):
        self.inner = inner^
        self.function = function

    def __next__(mut self) raises Stop -> K:
        while True:
            var taken = TAKE
            var x = taken^
            if self.function(x):
                return x^
"

/-- What `take` gives. -/
def takeIterSource : String := "
struct Walk:
    var inner: I
    var left: Int

    def __init__(out self, var inner: I, left: Int):
        self.inner = inner^
        self.left = left

    def __next__(mut self) raises Stop -> K:
        if self.left <= 0:
            STOP
        var taken = TAKE
        self.left -= 1
        var x = taken^
        return x^
"

/-- What `drop` gives. The first call leaves elements out. -/
def dropIterSource : String := "
struct Walk:
    var inner: I
    var left: Int

    def __init__(out self, var inner: I, left: Int):
        self.inner = inner^
        self.left = left

    def __next__(mut self) raises Stop -> K:
        while self.left > 0:
            self.left -= 1
            var taken = TAKE
            var gone = taken^
        var x = TAKE
        return x^
"

/-- What `take_while` gives. -/
def takeWhileIterSource : String := "
struct Walk:
    var inner: I
    var function: F

    def __init__(out self, var inner: I, function: F):
        self.inner = inner^
        self.function = function

    def __next__(mut self) raises Stop -> K:
        var taken = TAKE
        var x = taken^
        if not self.function(x):
            STOP
        return x^
"

/-- What `drop_while` gives. -/
def dropWhileIterSource : String := "
struct Walk:
    var inner: I
    var function: F
    var found: Bool

    def __init__(out self, var inner: I, function: F):
        self.inner = inner^
        self.function = function
        self.found = False

    def __next__(mut self) raises Stop -> K:
        while True:
            var taken = TAKE
            var x = taken^
            if self.found or not self.function(x):
                self.found = True
                return x^
"

/-- What `cycle` gives: it starts again from a copy of the iterator. -/
def cycleIterSource : String := "
struct Walk:
    var first: I
    var inner: I

    def __init__(out self, var inner: I):
        self.first = inner.copy()
        self.inner = inner^

    def _again(mut self) raises Stop -> K:
        try:
            return TAKE
        except:
            self.inner = self.first.copy()
        return TAKE

    def __next__(mut self) raises Stop -> K:
        var taken = self._again()
        var x = taken^
        return x^
"

/-- What `count` gives. -/
def countIterSource : String := "
struct Walk:
    var at: Int
    var step: Int

    def __init__(out self, at: Int, step: Int):
        self.at = at
        self.step = step

    def __next__(mut self) -> Int:
        self.at += self.step
        return self.at - self.step
"

/-- What `repeat` gives: copies of a value that it holds. -/
def repeatIterSource : String := "
struct Walk:
    var value: K
    var left: Int

    def __init__(out self, value: K, left: Int):
        var x = value.copy()
        self.value = x^
        self.left = left

    def __next__(mut self) raises Stop -> K:
        if self.left <= 0:
            STOP
        self.left -= 1
        return self.value.copy()
"

/-- What `product` gives. It holds the element of the first iterator while it
walks a copy of the second, and until it has the next one. When that copy ends
it takes another, before it asks the first iterator. -/
def productIterSource : String := "
struct Walk:
    var inner: I
    var rest: J
    var held: List[A]
    var second: J
    var asks: Bool

    def __init__(out self, var inner: I, var second: J):
        self.inner = inner^
        self.held = List[A]()
        self.asks = True
        self.rest = second.copy()
        self.second = second^

    def _step(mut self) raises Stop -> B:
        while True:
            if self.asks:
                var taken = TAKE
                var x = taken^
                self.held.clear()
                self.held.append(x^)
                self.asks = False
            try:
                return AGAIN
            except:
                self.asks = True
                self.rest = self.second.copy()

    def __next__(mut self) raises Stop -> K:
        var taken = self._step()
        var b = taken^
        var a = self.held[0].copy()
        return (a^, b^)
"

/-- What `product` of `n` iterables gives, from one of the first and a `product` of
the others: the elements of its tuples in one. `Q1` and the following are the types of these.
`values` is that of `functionInits`. -/
def flatIterSource (copied : Bool) (values : List (String × Bool)) (n : Nat) : String :=
  let names (n : Nat) (f : Nat → String) := ", ".intercalate ((List.range n).map f)
  let rec rest : Nat → Nat → String
    | 0, k | 1, k => s!"inner{k}^"
    | m + 1, k => s!"Q{k}(inner{k}^, {rest m (k + 1)})"
  let init (values : List (String × Bool)) (own : Bool) :=
    let isValue (k : Nat) := (values.lookup s!"I{k}").isSome
    s!"
    def __init__(out self, {names n fun k => (if own then "var " else "") ++ s!"given{k}: {if isValue k then "Of" else ""}I{k}"}):
" ++ String.join ((List.range n).map fun k => if isValue k then s!"        var inner{k} = I{k}(given{k}{if own then "^" else ""})\n" else
      s!"        var inner{k} = given{k}{if own then "^" else ".copy()"}\n") ++ s!"        self.inner = I(inner0^, {rest (n - 1) 1})
"
  "
struct Walk:
    var inner: I
" ++ init [] true ++ (if values.isEmpty then "" else init values (values.any (·.2))) ++ (if copied then init [] false else "") ++ "
    def __init__(out self, var first: I0, var rest: Q1):
        self.inner = I(first^, rest^)

    def __next__(mut self) raises Stop -> K:
        var taken = TAKE
        var a, rest = taken^
        var x = a^
        var " ++ names (n - 1) (s!"x{·}") ++ " = rest^
        return (x^, " ++ names (n - 1) (s!"x{·}^") ++ ")
"

/-- What walks a copy of an iterator that can be copied, or one that no variable
holds. -/
def copiedIterSource : String := "
struct Walk:
    def __iter__(self) -> Self:
        return self.copy()

    def _into(var self) -> Self:
        return self^
"

/-- What walks an iterator that cannot. -/
def movedIterSource : String := "
struct Walk:
    def __iter__(var self) -> Self:
        return self^

    def _into(var self) -> Self:
        return self^
"

/-- What `next` gives: the element moves once more than `__next__` moves it. -/
def nextIterSource : String := "
struct Walk:
    def _next(mut self) raises Stop -> K:
        var x = TAKEN
        return x^
"

/-- How many elements an iterator still gives, at least and at most, which is
negative when it does not know. `LEAST` and `MOST` say it. -/
def boundsIterSource : String := "
struct Walk:
    def _least(self) -> Int:
        return LEAST

    def _most(self) -> Int:
        return MOST

    def bounds(self) -> Bounds:
        var most = self._most()
        if most < 0:
            return (self._least(), Bound(None))
        return (self._least(), Bound(most))
"

/-- The list of the elements that a copy of an iterator gives. Another copy says
how many there are at least. `DRAWN` asks the copy for its next element. -/
def listedIterSource : String := "
struct Walk:
    def _listed(self) -> List[K]:
        var hint = self.copy()
        var out = List[K]()
        out.reserve(hint._least())
        var walk = self.copy()
        while True:
            try:
                var taken = DRAWN
                var second = taken^
                var third = second^
                out.append(third^)
            except:
                break
        return out^
"

/-- What takes the elements that an iterator still gives: their number, and the
one after `n` others. -/
def takenIterSource : String := "
struct Walk:
    def count(var self) -> Int:
        var n = 0
        while True:
            try:
                _ = TAKEN
                n += 1
            except:
                break
        return n

    def nth(var self, n: Int) -> Maybe:
        var left = n
        if n < 0:
            # The run ends here.
            var none = [n]
            left = none[n]
        while True:
            try:
                if left <= 0:
                    return Maybe(TAKEN)
                _ = TAKEN
                left -= 1
            except:
                break
        return Maybe(None)
"

/-- The length of an iterator over a view: how many elements it still gives. -/
def measuredIterSource : String := "
struct Walk:
    def __len__(self) -> Int:
        return self.size - self.at
"

/-- What tells whether any or all of the elements that an iterator still gives
hold. It asks for no more than it needs. -/
def testedIterSource : String := "
struct Walk:
    def _any(var self) -> Bool:
        while True:
            try:
                if TAKEN:
                    return True
            except:
                break
        return False

    def _all(var self) -> Bool:
        while True:
            try:
                if not TAKEN:
                    return False
            except:
                break
        return True
"

/-- What `zip` is given for one of its iterables: an iterator, a pointer to one that it copies,
which lives as long as it, a pointer to an `Optional`, of which it makes an iterator itself, or such a
value of its own. -/
inductive ZipPart where
  | iterator
  | borrowed
  | borrowedValue
  | value
deriving BEq

/-- What `zip` gives. It copies or moves one iterator after the other (`functionInits`). -/
def zipIterSource (copied : Bool) (held : List ZipPart) : String :=
  let all := held.zipIdx
  let points (h : ZipPart) := h == .borrowed || h == .borrowedValue
  let names (f : Nat → String) := ", ".intercalate (all.map fun (_, k) => f k)
  let each (f : ZipPart × Nat → String) := String.join (all.map f)
  let init (own : Bool) (values := false) :=
    let given := all.map fun (h, k) => if points h then s!"given{k}: P{k}" else
      (if own then "var " else "") ++ s!"given{k}: {if values && h == .value then "Of" else ""}I{k}"
    s!"    def __init__(out self, {", ".intercalate given}):\n" ++ each fun (h, k) =>
      let made := match h with
        | .borrowedValue => s!"I{k}(given{k}[])"
        | .borrowed => s!"given{k}[].copy()"
        | _ => if values && h == ZipPart.value then s!"I{k}(given{k}^)" else s!"given{k}{if own then "^" else ".copy()"}"
      s!"        var inner{k} = {made}\n        var moved{k} = inner{k}^\n        self.inner{k} = moved{k}^\n" ++
      if points h then s!"        self.held{k} = given{k}\n" else ""
  "struct Walk:\n" ++ each (fun (h, k) => s!"    var inner{k}: I{k}\n" ++ if points h then s!"    var held{k}: P{k}\n" else "") ++
  (if held.any points then init false else init true ++ (if held.contains ZipPart.value then init true true else "") ++ (if copied then init false else "") ++
    s!"    def __init__(out self, {names fun k => s!"var inner{k}: I{k}"}):\n" ++ each fun (_, k) => s!"        self.inner{k} = inner{k}^\n") ++
  "    def __next__(mut self) raises Stop -> K:\n" ++
  each (fun (_, k) =>
    s!"        var taken{k} = TAKE{k}\n        var got{k} = taken{k}^\n        var held{k} = got{k}^\n        var x{k} = held{k}^\n") ++
  "        return (" ++ names (fun k => s!"x{k}^") ++ (if held.length == 1 then ",)\n" else ")\n")

end MojoGrimoire.Parse
