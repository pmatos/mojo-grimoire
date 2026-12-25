/-!
The text of the types of counters (#2061), in the language itself, with the
names of `MojoGrimoire.Parse.libraryStructs`: `K` stands for the type of the
keys, `Pairs` for the counter itself, `Counted` for a key with its count and
`Held` for the variant of a key or a count. A counter is a dictionary from its
keys to `Int` with these methods in place of the dictionary's of their names.
-/

namespace MojoGrimoire.Parse

/-- A key with its count. -/
def countedSource : String := "
struct Counted:
    var _value: K
    var _count: Int

    def __init__(out self, value: K, count: Int):
        self._value = value.copy()
        self._count = count

    def __getitem__(self, idx: Int) -> Held:
        if idx == 0:
            var held: Held = self._value.copy()
            return held^
        var count: Held = self._count
        return count^
"

/-- What every counter has beside what a dictionary has. -/
def counterSource : String := "
struct Pairs:
    @staticmethod
    def _ofList(keys: List[K]) -> Pairs:
        var result = Pairs()
        for i in range(len(keys)):
            var key = keys[i].copy()
            var given = key^
            var own = given^
            result._raiseOwn(own^, 1)
        return result^

    @staticmethod
    def fromkeys(keys: List[K], value: Int) -> Pairs:
        var result = Pairs()
        for i in range(len(keys)):
            result.__setitem__(keys[i], value)
        return result^

    def _raise(mut self, key: K, count: Int):
        var own = key.copy()
        self._raiseOwn(own^, count)

    def _raiseOwn(mut self, var key: K, count: Int):
        self._makeRoom()
        var hash = self._hash(key)
        var i = self._find(key, hash)
        if i < 0:
            self._add(Entry(key^, count), hash)
        else:
            self._entries[i].value += count

    def __setitem__(mut self, key: K, value: Int):
        self._makeRoom()
        var hash = self._hash(key)
        var entry = Entry(key.copy(), value)
        var i = self._find(entry.key, hash)
        if i < 0:
            self._add(entry^, hash)
        else:
            self._entries[i] = entry^

    def __getitem__(self, key: K) -> Int:
        return self.get(key, 0)

    def total(self) -> Int:
        var sum = 0
        for i in range(len(self._entries)):
            sum += self._entries[i].value
        return sum

    def elements(self) -> List[K]:
        var result = List[K]()
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            for _ in range(self._entries[j].value):
                result.append(self._entries[j].key.copy())
        return result^

    def _ranked(self) -> List[Int]:
        var ranks = List[Int]()
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            var low = 0
            var high = len(ranks)
            while low < high:
                var middle = (low + high) // 2
                if self._entries[ranks[middle]].value < self._entries[j].value:
                    high = middle
                else:
                    low = middle + 1
            ranks.insert(low, j)
        return ranks^

    def most_common(self, n: Int) -> List[Counted]:
        var result = List[Counted]()
        if len(self._entries) > 32:
            var ranks = self._ranked()
            for i in range(min(n, len(ranks))):
                result._put(i, Counted(self._entries[ranks[i]].key, self._entries[ranks[i]].value))
            return result^
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            result.append(Counted(self._entries[j].key, self._entries[j].value))
        for i in range(1, len(result)):
            var pair = result._take(i)
            var held = pair^
            var j = i
            while j > 0 and result[j - 1]._count < held._count:
                j -= 1
                var less = result._take(j)
                var shifted = less^
                result._put(j, shifted^)
            var placed = held^
            result._put(j, placed^)
        while len(result) > max(n, 0):
            _ = result._take(len(result) - 1)
        return result^

    def popitem(mut self) raises -> Counted:
        if len(self._entries) == 0:
            raise Error(\"EmptyDictError()\")
        var entry = self._take(_tableAt(self._table, len(self._entries) - 1))
        var last = entry^
        return Counted(last.key, last.value)

    def _trim(mut self):
        var i = 0
        var seen = 0
        while seen < len(self._entries):
            seen += 1
            var j = _tableAt(self._table, i)
            if self[self._entries[j].key] <= 0:
                var key = self._entries[j].key.copy()
                _ = self.pop(key, 0)
            else:
                i += 1

    def _keep(mut self, key: K, count: Int):
        if count > 0:
            self.__setitem__(key, count)

    def update(mut self, other: Pairs):
        for i in range(len(other._entries)):
            var j = _tableAt(other._table, i)
            self._raise(other._entries[j].key, other._entries[j].value)

    def subtract(mut self, other: Pairs):
        for i in range(len(other._entries)):
            var j = _tableAt(other._table, i)
            self._raise(other._entries[j].key, -other._entries[j].value)

    def __add__(self, other: Pairs) -> Pairs:
        var sum = Pairs()
        sum.update(self)
        sum.update(other)
        return sum.__pos__()

    def __sub__(self, other: Pairs) -> Pairs:
        var result = self.copy()
        result.subtract(other)
        return result.__pos__()

    def __or__(self, other: Pairs) -> Pairs:
        var result = Pairs()
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            result._keep(self._entries[j].key, max(self[self._entries[j].key], other[self._entries[j].key]))
        for i in range(len(other._entries)):
            var j = _tableAt(other._table, i)
            if other._entries[j].key not in self:
                if other[other._entries[j].key] > 0:
                    result.__setitem__(other._entries[j].key, other[other._entries[j].key])
        return result^

    def __and__(self, other: Pairs) -> Pairs:
        var result = Pairs()
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            if self._entries[j].key in other:
                result.__setitem__(self._entries[j].key, min(self[self._entries[j].key], other[self._entries[j].key]))
        return result^

    def __pos__(self) -> Pairs:
        var result = Pairs()
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            result._keep(self._entries[j].key, self._entries[j].value)
        return result^

    def __neg__(self) -> Pairs:
        var result = Pairs()
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            result._keep(self._entries[j].key, -self._entries[j].value)
        return result^

    def __iadd__(mut self, other: Pairs):
        self.update(other)
        self._trim()

    def __isub__(mut self, other: Pairs):
        self.subtract(other)
        self._trim()

    def __ior__(mut self, other: Pairs):
        for i in range(len(other._entries)):
            var j = _tableAt(other._table, i)
            var count = max(self[other._entries[j].key], other._entries[j].value)
            if other._entries[j].value > 0:
                self.__setitem__(other._entries[j].key, count)

    def __iand__(mut self, other: Pairs):
        var i = 0
        var seen = 0
        while seen < len(self._entries):
            seen += 1
            var j = _tableAt(self._table, i)
            var key = self._entries[j].key.copy()
            if key in other:
                self._entries[j].value = min(self._entries[j].value, other[key])
                i += 1
            else:
                _ = self._take(j)

    def le(self, other: Pairs) -> Bool:
        for i in range(len(self._entries)):
            if self[self._entries[i].key] > other[self._entries[i].key]:
                return False
        return True

    def lt(self, other: Pairs) -> Bool:
        for i in range(len(self._entries)):
            if self[self._entries[i].key] >= other[self._entries[i].key]:
                return False
        return True

    def ge(self, other: Pairs) -> Bool:
        return other.le(self)

    def gt(self, other: Pairs) -> Bool:
        return other.lt(self)

    def __eq__(self, other: Pairs) -> Bool:
        for i in range(len(self._entries)):
            if self[self._entries[i].key] != other[self._entries[i].key]:
                return False
        for i in range(len(other._entries)):
            if other[other._entries[i].key] != self[other._entries[i].key]:
                return False
        return True

    def __ne__(self, other: Pairs) -> Bool:
        return not self.__eq__(other)
"

/-- What makes a counter of keys given one by one, which are the
parameters. -/
def counterLiteralSource : String := "
struct Literal:
    @staticmethod
    def _of(PARAMETERS) -> Pairs:
        var result = Pairs()
BODY        return result^
"

/-- What a counter has whose keys can be written: its pairs, the greatest
count first. -/
def writtenCounterSource : String := "
struct Pairs:
    def write_to(self, mut writer: Some[Writer]):
        var ranks = self._ranked()
        writer._writeOne(\"{\")
        for i in range(len(ranks)):
            if i > 0:
                writer._writeOne(\", \")
            writer._writeOne(self._entries[ranks[i]].key)
            writer._writeOne(\": \")
            writer._writeOne(self._entries[ranks[i]].value)
        writer._writeOne(\"}\")
"

end MojoGrimoire.Parse
