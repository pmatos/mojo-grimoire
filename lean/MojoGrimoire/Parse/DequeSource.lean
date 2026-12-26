/-!
The text of the type of deques (#2061), in the language itself, with the
names of `MojoGrimoire.Parse.libraryStructs`: `K` stands for the type of the
elements and `Ring` for the deque itself. The elements lie in a ring of
places, a power of two of them, which doubles when it is full and halves when
a quarter of it is in use. Here a list holds the elements in order, the
number of places is a field, and the methods move the elements that a change
of the ring moves.
-/

namespace MojoGrimoire.Parse

/-- What every deque has. -/
def dequeSource : String := "
struct Ring:
    var _entries: List[K]
    var _places: Int
    var _least: Int
    var _most: Int
    var _shrinks: Bool

    def __init__(out self):
        self._entries = List[K]()
        self._places = 64
        self._least = 64
        self._most = 0
        self._shrinks = True

    @staticmethod
    def _whole(var entries: List[K], places: Int, least: Int, most: Int, shrinks: Bool) -> Ring:
        var result = Ring()
        result._entries = entries^
        result._places = places
        result._least = least
        result._most = most
        result._shrinks = shrinks
        return result^

    @staticmethod
    def _power(least: Int) -> Int:
        var places = 1
        while places < least:
            places *= 2
        return places

    @staticmethod
    def _sized(capacity: Int, min_capacity: Int, maxlen: Int, shrink: Bool) -> Ring:
        var result = Ring()
        if min_capacity > 0:
            result._least = Ring._power(min_capacity)
        if capacity > 0:
            result._places = Ring._power(capacity)
        if maxlen > 0:
            result._most = maxlen
            result._places = min(result._places, Ring._power(maxlen + 1))
        result._shrinks = shrink
        return result^

    @staticmethod
    def _holding(var elements: List[K], capacity: Int, min_capacity: Int, maxlen: Int, shrink: Bool) -> Ring:
        var result = Ring._sized(capacity, min_capacity, maxlen, shrink)
        result.extend(elements^)
        return result^

    @staticmethod
    def _of(var elements: List[K]) -> Ring:
        var result = Ring()
        result._places = max(64, Ring._power(len(elements) + 1))
        result._entries = elements^
        return result^

    def __len__(self) -> Int:
        return len(self._entries)

    def __bool__(self) -> Bool:
        return len(self._entries) != 0

    def _resize(mut self, places: Int):
        self._places = places
        for i in range(len(self._entries)):
            var value = self._entries._take(i)
            var placed = value^
            self._entries._put(i, placed^)

    def _filled(mut self):
        if len(self._entries) == self._places:
            self._resize(self._places * 2)

    def _emptied(mut self):
        if self._shrinks and self._places > self._least and len(self._entries) * 4 <= self._places:
            self._resize(self._places // 2)

    def _full(self) -> Bool:
        return self._most > 0 and len(self._entries) == self._most

    def append(mut self, var value: K):
        if self._full():
            _ = self._entries._take(0)
        var placed = value^
        self._entries._put(len(self._entries), placed^)
        self._filled()

    def appendleft(mut self, var value: K):
        if self._full():
            _ = self._entries._take(len(self._entries) - 1)
        var placed = value^
        self._entries._put(0, placed^)
        self._filled()

    def _extended(mut self, var values: List[K], left: Bool):
        var excess = 0
        if self._most > 0:
            excess = max(len(self._entries) + len(values) - self._most, 0)
        for i in range(min(excess, len(self._entries))):
            if left:
                _ = self._entries._take(len(self._entries) - 1)
            else:
                _ = self._entries._take(0)
            excess -= 1
        for i in range(excess):
            var value = values._take(0)
            var given = value^
            var lost = given^
            _ = lost^
        if len(self._entries) + len(values) >= self._places:
            self._resize(Ring._power(len(self._entries) + len(values) + 1))
        for i in range(len(values)):
            var value = values._take(0)
            var given = value^
            var own = given^
            var placed = own^
            if left:
                self._entries._put(0, placed^)
            else:
                self._entries._put(len(self._entries), placed^)

    def extend(mut self, var values: List[K]):
        self._extended(values^, False)

    def extendleft(mut self, var values: List[K]):
        self._extended(values^, True)

    def insert(mut self, idx: Int, var value: K) raises:
        if self._full():
            raise Error(\"IndexError: Deque is already at its maximum size\")
        if idx != len(self._entries):
            self._checked(idx)
        if idx * 2 <= len(self._entries):
            for j in range(idx):
                var moved = self._entries._take(j)
                var placed = moved^
                self._entries._put(j, placed^)
        else:
            for k in range(len(self._entries) - idx):
                var j = len(self._entries) - 1 - k
                var moved = self._entries._take(j)
                var placed = moved^
                self._entries._put(j, placed^)
        var own = value^
        self._entries._put(idx, own^)
        self._filled()

    def _checked(self, i: Int):
        ref element = self._entries[i]

    def _taken(mut self, i: Int) -> K:
        var value = self._entries._take(i)
        var taken = value^
        self._emptied()
        return taken^

    def pop(mut self) raises -> K:
        if len(self._entries) == 0:
            raise Error(\"IndexError: Deque is empty\")
        return self._taken(len(self._entries) - 1)

    def popleft(mut self) raises -> K:
        if len(self._entries) == 0:
            raise Error(\"IndexError: Deque is empty\")
        return self._taken(0)

    def _next(mut self) -> K:
        var value = self._entries._take(0)
        return value^

    def deinit_with(deinit self, _ends: def(var K) thin -> None):
        for _ in range(len(self._entries)):
            _ends(self._entries._take(0))

    def _deinitRead(deinit self, _ends: def(K) thin -> None):
        for _ in range(len(self._entries)):
            _ends(self._entries._take(0))

    def clear(mut self):
        self._entries.clear()
        self._places = self._least

    def reverse(mut self):
        var last = len(self._entries) - 1
        for i in range(len(self._entries) // 2):
            self._entries.swap_elements(last - i, i)

    def rotate(mut self):
        self.rotate(1)

    def rotate(mut self, n: Int):
        if len(self._entries) == 0:
            return
        for i in range(n):
            var value = self._entries._take(len(self._entries) - 1)
            var placed = value^
            self._entries._put(0, placed^)
        for i in range(-n):
            var value = self._entries._take(0)
            var placed = value^
            self._entries._put(len(self._entries), placed^)
"

/-- What a deque has whose elements can be copied. -/
def copiedDequeSource : String := "
struct Ring:
    def peek(self) raises -> K:
        if len(self._entries) == 0:
            raise Error(\"IndexError: Deque is empty\")
        return self._entries[len(self._entries) - 1].copy()

    def peekleft(self) raises -> K:
        if len(self._entries) == 0:
            raise Error(\"IndexError: Deque is empty\")
        return self._entries[0].copy()

    def __iadd__(mut self, other: Ring):
        for i in range(len(other._entries)):
            self.append(other._entries[i].copy())

    def __add__(self, other: Ring) -> Ring:
        var result = self.copy()
        result.__iadd__(other)
        return result^

    def __imul__(mut self, n: Int):
        if n <= 0:
            self.clear()
            return
        var once = self.copy()
        for i in range(n - 1):
            self.__iadd__(once)

    def __mul__(self, n: Int) -> Ring:
        if n <= 0:
            var none = Ring()
            none._places = self._least
            none._least = self._least
            none._most = self._most
            none._shrinks = self._shrinks
            return none^
        var result = self.copy()
        for i in range(n - 1):
            result.__iadd__(self)
        return result^
"

/-- What a deque has whose elements can be compared. -/
def equalDequeSource : String := "
struct Ring:
    def __contains__(self, value: K) -> Bool:
        for i in range(len(self._entries)):
            if self._entries[i] == value:
                return True
        return False

    def __eq__(self, other: Ring) -> Bool:
        if len(self._entries) != len(other._entries):
            return False
        for i in range(len(self._entries)):
            if self._entries[i] != other._entries[i]:
                return False
        return True

    def __ne__(self, other: Ring) -> Bool:
        return not self.__eq__(other)

    def count(self, value: K) -> Int:
        var n = 0
        for i in range(len(self._entries)):
            if self._entries[i] == value:
                n += 1
        return n

    def index(self, value: K) raises -> Int:
        return self.index(value, 0, len(self._entries))

    def index(self, value: K, start: Int) raises -> Int:
        return self.index(value, start, len(self._entries))

    def index(self, value: K, start: Int, stop: Int) raises -> Int:
        var n = len(self._entries)
        var first = start
        if first < 0:
            first += n
        var end = stop
        if end < 0:
            end += n
        for i in range(max(0, min(first, n)), max(0, min(end, n))):
            if self._entries[i] == value:
                return i
        raise Error(\"ValueError: Given element is not in deque\")

    def remove(mut self, value: K) raises:
        var i = self.index(value)
        _ = self._entries._take(i)
        var after = len(self._entries) - i
        if i < after:
            for k in range(i):
                var moved = self._entries._take(i - 1 - k)
                var placed = moved^
                self._entries._put(i - 1 - k, placed^)
        else:
            for j in range(i, len(self._entries)):
                var moved = self._entries._take(j)
                var placed = moved^
                self._entries._put(j, placed^)
        self._emptied()
"

/-- What a deque has whose elements can be written. -/
def writtenDequeSource : String := "
struct Ring:
    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"[\")
        for i in range(len(self._entries)):
            if i > 0:
                writer._writeOne(\", \")
            writer._writeOne(self._entries[i])
        writer._writeOne(\"]\")
"

end MojoGrimoire.Parse
