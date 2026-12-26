/-!
The text of the type of sets of small numbers (#2061), in the language itself,
with the names of `MojoGrimoire.Parse.libraryStructs`: `Bits` stands for the
type itself and `N` for the number of the numbers that it can hold. A list
says for each of them whether it is in the set.
-/

namespace MojoGrimoire.Parse

/-- What every set of numbers below `N` has. -/
def bitSetSource : String := "
struct Bits:
    var _entries: List[Bool]

    def __init__(out self):
        self._entries = List[Bool](length=N, fill=False)

    @staticmethod
    def _from(entries: List[Bool]) -> Bits:
        var result = Bits()
        for i in range(min(N, len(entries))):
            result._entries[i] = entries[i]
        return result^

    def __len__(self) -> Int:
        var n = 0
        for i in range(N):
            if self._entries[i]:
                n += 1
        return n

    def __bool__(self) -> Bool:
        return self.__len__() != 0

    def set(mut self, idx: Int):
        self._entries[idx] = True

    def clear(mut self, idx: Int):
        self._entries[idx] = False

    def toggle(mut self, idx: Int):
        self._entries[idx] = not self._entries[idx]

    def test(self, idx: Int) -> Bool:
        return self._entries[idx]

    def _range(self, value: Bool, lo: Int, hi: Int) -> Bool:
        for i in range(lo, hi):
            if self._entries[i] != value:
                return False
        return True

    def set_all(mut self):
        for i in range(N):
            self._entries[i] = True

    def clear_all(mut self):
        for i in range(N):
            self._entries[i] = False

    def toggle_all(mut self):
        for i in range(N):
            self._entries[i] = not self._entries[i]

    def union(self, other: Bits) -> Bits:
        var result = Bits()
        for i in range(N):
            result._entries[i] = self._entries[i] or other._entries[i]
        return result^

    def intersection(self, other: Bits) -> Bits:
        var result = Bits()
        for i in range(N):
            result._entries[i] = self._entries[i] and other._entries[i]
        return result^

    def difference(self, other: Bits) -> Bits:
        var result = Bits()
        for i in range(N):
            result._entries[i] = self._entries[i] and not other._entries[i]
        return result^

    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"{\")
        var first = True
        for i in range(N):
            if self._entries[i]:
                if not first:
                    writer._writeOne(\", \")
                first = False
                writer._writeOne(i)
        writer._writeOne(\"}\")
"

/-- The set of the places of a vector of `N` truth values, `Lanes`, that hold
`True`. -/
def lanesBitSetSource : String := "
struct Bits:
    @staticmethod
    def _ofLanes(lanes: Lanes) -> Bits:
        var result = Bits()
        for i in range(N):
            result._entries[i] = lanes[i]
        return result^
"

end MojoGrimoire.Parse
