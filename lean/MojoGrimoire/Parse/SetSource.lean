/-!
The text of the types of sets (#1770), in the language itself, with the
names of `MojoGrimoire.Parse.libraryStructs`: `K` stands for the type of the
elements, `Elements` for the set itself and `Maybe` for an optional element.
-/

namespace MojoGrimoire.Parse

/-- What every set has. -/
def setSource : String := "
struct Elements:
    var _entries: List[K]
    var _table: List[Int]

    def __init__(out self):
        self._entries = List[K]()
        self._table = _tableNew(0)

    @staticmethod
    def _whole(var entries: List[K], var table: List[Int]) -> Elements:
        var result = Elements()
        result._entries = entries^
        result._table = table^
        return result^

    def _hash(self, key: K) -> Int:
        var hasher = Hasher()
        hasher._update(key)
        return _hashDone(hasher._state)

    def _find(self, key: K, hash: Int) -> Int:
        var n = 0
        var i = _tableFind(self._table, hash, n)
        while i >= 0:
            if self._entries[i] == key:
                return i
            n += 1
            i = _tableFind(self._table, hash, n)
        return -1

    def _makeRoom(mut self):
        if _tableCrowded(self._table):
            var moves = _tableMoves(self._table)
            for i in range(len(moves)):
                var entry = self._entries._take(i)
                var moved = entry^
                var placed = moved^
                self._entries._put(i, placed^)
            for i in range(len(moves)):
                var entry = self._entries._take(moves[i])
                self._entries._put(len(self._entries), entry^)
            self._table = _tableRebuilt(self._table)

    def _add(mut self, var key: K, hash: Int):
        var placed = key^
        self._entries._put(_tablePlace(self._table, hash), placed^)
        self._table = _tableAdded(self._table, hash)

    def add(mut self, var t: K):
        self._makeRoom()
        var hash = self._hash(t)
        var own = t^
        var i = self._find(own, hash)
        if i < 0:
            self._add(own^, hash)
        else:
            self._entries[i] = own^

    def insert(mut self, var t: K) -> Maybe:
        self._makeRoom()
        var hash = self._hash(t)
        var own = t^
        var i = self._find(own, hash)
        if i < 0:
            self._add(own^, hash)
            return None
        var old = self._entries._take(i)
        var placed = own^
        self._entries._put(i, placed^)
        var taken = old^
        var pair = taken^
        var held = pair^
        var key = held^
        return key^

    def __contains__(self, t: K) -> Bool:
        return self._find(t, self._hash(t)) >= 0

    def __len__(self) -> Int:
        return len(self._entries)

    def __bool__(self) -> Bool:
        return len(self._entries) != 0

    def _take(mut self, i: Int) -> K:
        self._table = _tableRemoved(self._table, i)
        var key = self._entries._take(i)
        return key^

    def _next(mut self) -> K:
        var key = self._take(_tableAt(self._table, 0))
        var first = key^
        return first^

    def remove(mut self, t: K) raises:
        var i = self._find(t, self._hash(t))
        if i < 0:
            raise Error(\"DictKeyError[KEY]()\")
        _ = self._take(i)

    def discard(mut self, value: K):
        var i = self._find(value, self._hash(value))
        if i >= 0:
            _ = self._take(i)

    def pop(mut self) raises -> K:
        if len(self._entries) == 0:
            raise Error(\"Pop on empty set\")
        var key = self._take(_tableAt(self._table, len(self._entries) - 1))
        var last = key^
        return last^

    def clear(mut self):
        self._entries.clear()
        self._table = _tableCleared(self._table)
"

/-- What a set has too in a program that calls `deinit_with` (`namesEnds`). -/
def endedSetSource : String := "
struct Elements:
    def deinit_with(deinit self, _ends: def(var K) thin -> None):
        for _ in range(len(self._entries)):
            var key = self._entries._take(0)
            var taken = key^
            _ends(taken^)

    def _deinitRead(deinit self, _ends: def(K) thin -> None):
        for _ in range(len(self._entries)):
            var key = self._entries._take(0)
            var taken = key^
            _ends(taken)
            _ = taken^
"

/-- The search for a value, whose statements replace `BODY`. -/
def containsSource : String := "
struct Lookup:
    @staticmethod
    def _of(row: Row, value: K) -> Bool:
BODY        return False
"

/-- What makes a set of the elements of a literal, which are the
parameters. -/
def setLiteralSource : String := "
struct Literal:
    @staticmethod
    def _of(PARAMETERS) -> Elements:
        var result = Elements()
BODY        return result^
"

/-- What a set has whose elements can be copied: every method that takes
another set. -/
def copiedSetSource : String := "
struct Elements:
    @staticmethod
    def _from(elements: List[K]) -> Elements:
        var result = Elements()
        for i in range(len(elements)):
            result.add(elements[i].copy())
        return result^

    def update(mut self, other: Elements):
        for i in range(len(other._entries)):
            self.add(other._entries[_tableAt(other._table, i)].copy())

    def union(self, other: Elements) -> Elements:
        var result = self.copy()
        result.update(other)
        return result^

    def _chosen(self, other: Elements, common: Bool) -> Elements:
        var result = Elements()
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            if other.__contains__(self._entries[j]) == common:
                result.add(self._entries[j].copy())
        return result^

    def intersection(self, other: Elements) -> Elements:
        return self._chosen(other, True)

    def difference(self, other: Elements) -> Elements:
        return self._chosen(other, False)

    def symmetric_difference(self, other: Elements) -> Elements:
        var result = self._chosen(other, False)
        for i in range(len(other._entries)):
            var j = _tableAt(other._table, i)
            if not self.__contains__(other._entries[j]):
                result.add(other._entries[j].copy())
        return result^

    def difference_update(mut self, other: Elements):
        for i in range(len(other._entries)):
            self.discard(other._entries[_tableAt(other._table, i)])

    def intersection_update(mut self, other: Elements):
        if len(other._entries) < len(self._entries):
            self = other._chosen(self, True)
        else:
            var gone = self._chosen(other, False)
            self.difference_update(gone)

    def symmetric_difference_update(mut self, other: Elements):
        self = self.symmetric_difference(other)

    def __or__(self, other: Elements) -> Elements:
        return self.union(other)

    def __and__(self, other: Elements) -> Elements:
        return self.intersection(other)

    def __sub__(self, other: Elements) -> Elements:
        return self.difference(other)

    def __xor__(self, other: Elements) -> Elements:
        return self.symmetric_difference(other)

    def __ior__(mut self, other: Elements):
        self.update(other)

    def __iand__(mut self, other: Elements):
        self.intersection_update(other)

    def __isub__(mut self, other: Elements):
        self.difference_update(other)

    def __ixor__(mut self, other: Elements):
        self.symmetric_difference_update(other)

    def issubset(self, other: Elements) -> Bool:
        if len(self._entries) > len(other._entries):
            return False
        for i in range(len(self._entries)):
            if not other.__contains__(self._entries[_tableAt(self._table, i)]):
                return False
        return True

    def isdisjoint(self, other: Elements) -> Bool:
        for i in range(len(self._entries)):
            if other.__contains__(self._entries[_tableAt(self._table, i)]):
                return False
        return True

    def issuperset(self, other: Elements) -> Bool:
        return other.issubset(self)

    def __le__(self, other: Elements) -> Bool:
        return self.issubset(other)

    def __ge__(self, other: Elements) -> Bool:
        return other.issubset(self)

    def __lt__(self, other: Elements) -> Bool:
        return self.issubset(other) and len(self._entries) < len(other._entries)

    def __gt__(self, other: Elements) -> Bool:
        return other.issubset(self) and len(other._entries) < len(self._entries)

    def __eq__(self, other: Elements) -> Bool:
        if len(self._entries) != len(other._entries):
            return False
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            if other._find(self._entries[j], _tableHash(self._table, j)) < 0:
                return False
        return True

    def __ne__(self, other: Elements) -> Bool:
        return not self.__eq__(other)
"

/-- What a set has whose elements can be written. -/
def writtenSetSource : String := "
struct Elements:
    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"{\")
        for i in range(len(self._entries)):
            if i > 0:
                writer._writeOne(\", \")
            writer._writeOpen()
            writer._writeOne(self._entries[_tableAt(self._table, i)])
            writer._writeClose()
        writer._writeOne(\"}\")
"

end MojoGrimoire.Parse
