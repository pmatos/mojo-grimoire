/-!
The text of the types of dictionaries (#1770), in the language itself, with
the names of `MojoGrimoire.Parse.libraryStructs`: `K` and `V` stand for the
types of the keys and the values, `Entry` for that of the pairs and `Pairs`
for the dictionary itself. `Maybe` is an optional value, and `MaybeEntry` an
optional pair.
-/

namespace MojoGrimoire.Parse

/-- A pair of a dictionary. -/
def entrySource : String := "
struct Entry:
    var key: K
    var value: V

    def __init__(out self, var key: K, var value: V):
        self.key = key^
        self.value = value^

    @staticmethod
    def _whole(var key: K, var value: V) -> Entry:
        return Entry(key^, value^)

    def reap_key(deinit self) -> K:
        return self.key^

    def reap_value(deinit self) -> V:
        return self.value^
"

/-- What a pair has too in a program that calls `deinit_with` (`namesEnds`). -/
def endedEntrySource : String := "
struct Entry:
    def _end(deinit self, f: def(var K, var V) thin -> None):
        f(self.key^, self.value^)

    def _endRead(deinit self, f: def(K, V) thin -> None):
        f(self.key, self.value)
        _ = self.value^
        _ = self.key^

    def _endReadKey(deinit self, f: def(K, var V) thin -> None):
        f(self.key, self.value^)
        _ = self.key^

    def _endReadValue(deinit self, f: def(var K, V) thin -> None):
        f(self.key^, self.value)
        _ = self.value^

    def _endLost(deinit self):
        _ = self.value^
        _ = self.key^
"

/-- What every dictionary has. -/
def dictSource : String := "
struct Pairs:
    var _entries: List[Entry]
    var _table: List[Int]

    def __init__(out self):
        self._entries = List[Entry]()
        self._table = _tableNew(0)

    @staticmethod
    def _sized(capacity: Int) -> Pairs:
        var result = Pairs()
        result._table = _tableNew(capacity)
        return result^

    @staticmethod
    def _whole(var entries: List[Entry], var table: List[Int]) -> Pairs:
        var result = Pairs()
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
            if self._entries[i].key == key:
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
        elif _tableLoose(self._table):
            self._table = _tablePacked(self._table)

    def _add(mut self, var entry: Entry, hash: Int):
        var placed = entry^
        self._entries._put(_tablePlace(self._table, hash), placed^)
        self._table = _tableAdded(self._table, hash)

    def __setitem__(mut self, var key: K, var value: V):
        var hash = self._hash(key)
        self._store(key^, value^, hash)

    def _store(mut self, var key: K, var value: V, hash: Int):
        var entry = Entry(key^, value^)
        self._makeRoom()
        var i = self._find(entry.key, hash)
        if i < 0:
            self._add(entry^, hash)
        else:
            self._entries[i] = entry^

    def __getitem__(ref self, ref key: K) raises Missing -> ref [self._entries[0].value] V:
        var i = self._find(key, self._hash(key))
        if i < 0:
            raise MISSING
        return self._entries[i].value

    def __contains__(self, key: K) -> Bool:
        return self._find(key, self._hash(key)) >= 0

    def __len__(self) -> Int:
        return len(self._entries)

    def __bool__(self) -> Bool:
        return len(self._entries) != 0

    def setdefault(mut self, var key: K, var default: V) -> ref [self._entries[0].value] V:
        self._makeRoom()
        var hash = self._hash(key)
        var i = self._find(key, hash)
        if i < 0:
            self._add(Entry(key^, default^), hash)
            i = _tableAt(self._table, len(self._entries) - 1)
        return self._entries[i].value

    def _take(mut self, i: Int) -> Entry:
        self._table = _tableRemoved(self._table, i)
        var entry = self._entries._take(i)
        return entry^

    def pop(mut self, ref key: K) raises Missing -> V:
        var i = self._find(key, self._hash(key))
        if i < 0:
            raise MISSING
        var entry = self._take(i)
        return entry^.reap_value()

    def pop(mut self, key: K, var default: V) -> V:
        var i = self._find(key, self._hash(key))
        if i < 0:
            return default^
        var entry = self._take(i)
        return entry^.reap_value()

    def popitem(mut self) raises Empty -> Entry:
        if len(self._entries) == 0:
            raise Empty()
        var entry = self._takeLast()
        return entry^

    def _takeLast(mut self) -> Entry:
        var i = _tableAt(self._table, len(self._entries) - 1)
        self._table = _tablePopped(self._table, i)
        var entry = self._entries._take(i)
        return entry^

    def insert(mut self, var key: K, var value: V) -> MaybeEntry:
        self._makeRoom()
        var hash = self._hash(key)
        var entry = Entry(key^, value^)
        var i = self._find(entry.key, hash)
        if i < 0:
            self._add(entry^, hash)
            return None
        var old = self._entries._take(i)
        var taken = old^
        var placed = entry^
        self._entries._put(i, placed^)
        return taken^

    def clear(mut self):
        self._entries.clear()
        self._table = _tableCleared(self._table)

    def _size(self) -> Int:
        return len(self._entries)

    def _at(self, i: Int) -> Int:
        return _tableAt(self._table, i)

    def _remove(mut self, i: Int):
        var k = _tableAt(self._table, i)
        self._table = _tableRemoved(self._table, k)
        _ = self._entries._take(k)

    def _pack(mut self):
        self._table = _tablePacked(self._table)

    def _next(mut self) -> K:
        var taken = self._take(_tableAt(self._table, 0))
        var entry = taken^
        return entry^.reap_key()

    def _changed(mut self) -> Int:
        return 0
"

/-- What a dictionary has too in a program that calls `deinit_with` (`namesEnds`). -/
def endedDictSource : String := "
struct Pairs:
    def deinit_with(deinit self, _ends: def(var K, var V) thin -> None):
        for _ in range(len(self._entries)):
            var entry = self._entries._take(0)
            var taken = entry^
            taken^._end(_ends)

    def _deinitRead(deinit self, _ends: def(K, V) thin -> None):
        for _ in range(len(self._entries)):
            var entry = self._entries._take(0)
            var taken = entry^
            taken^._endRead(_ends)

    def _deinitReadKey(deinit self, _ends: def(K, var V) thin -> None):
        for _ in range(len(self._entries)):
            var entry = self._entries._take(0)
            var taken = entry^
            taken^._endReadKey(_ends)

    def _deinitReadValue(deinit self, _ends: def(var K, V) thin -> None):
        for _ in range(len(self._entries)):
            var entry = self._entries._take(0)
            var taken = entry^
            taken^._endReadValue(_ends)
"

/-- What the dictionary of a function's `**k` has in another way (#1917): its keys
have a hash of their own. -/
def keywordDictSource : String := "
struct Pairs:
    def _hash(self, key: K) -> Int:
        return _keywordHash(key)
"

/-- What it has whose values can be copied. -/
def foundKeywordSource : String := "
struct Pairs:
    def find(self, key: K) -> Maybe:
        var i = self._find(key, self._hash(key))
        if i < 0:
            return None
        return self._entries[i].value.copy()
"

/-- What a dictionary has whose values can be copied. -/
def lookedUpDictSource : String := "
struct Pairs:
    def get(self, key: K) -> Maybe:
        var i = self._find(key, self._hash(key))
        if i < 0:
            return None
        return self._entries[i].value.copy()

    def get(self, key: K, var default: V) -> V:
        var i = self._find(key, self._hash(key))
        if i < 0:
            return default^
        return self._entries[i].value.copy()

    def find(self, key: K) -> Maybe:
        return self.get(key)
"

/-- What a dictionary has whose keys and values can be copied. -/
def copiedDictSource : String := "
struct Pairs:
    @staticmethod
    def _literal(var keys: List[K], var values: List[V]) -> Pairs:
        var result = Pairs()
        result._table = _tableNew(len(keys))
        for i in range(len(keys)):
            var built = Entry(keys[i].copy(), values[i].copy())
            var given = built^
            var taken = given^
            var pair = taken^
            var storedKey = pair.key.copy()
            var storedValue = pair.value.copy()
            _ = pair^
            result.__setitem__(storedKey^, storedValue^)
        _ = values^
        _ = keys^
        return result^

    def update(mut self, _other: Pairs):
        for i in range(len(_other._entries)):
            var j = _tableAt(_other._table, i)
            self._store(_other._entries[j].key.copy(), _other._entries[j].value.copy(), _tableHash(_other._table, j))

    def __or__(self, other: Pairs) -> Pairs:
        var result = self.copy()
        result.update(other)
        return result^

    def __ior__(mut self, other: Pairs):
        self.update(other)
"

/-- What a dictionary has whose values can be compared too. -/
def equalDictSource : String := "
struct Pairs:
    def __eq__(self, other: Pairs) -> Bool:
        if len(self._entries) != len(other._entries):
            return False
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            var k = other._find(self._entries[j].key, _tableHash(self._table, j))
            if k < 0:
                return False
            if self._entries[j].value != other._entries[k].value:
                return False
        return True

    def __ne__(self, other: Pairs) -> Bool:
        return not self.__eq__(other)
"

/-- What a dictionary has whose keys and values can be written. -/
def writtenDictSource : String := "
struct Pairs:
    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"{\")
        for i in range(len(self._entries)):
            var j = _tableAt(self._table, i)
            if i > 0:
                writer._writeOne(\", \")
            writer._writeOne(self._entries[j].key)
            writer._writeOne(\": \")
            writer._writeOne(self._entries[j].value)
        writer._writeOne(\"}\")
"

end MojoGrimoire.Parse
