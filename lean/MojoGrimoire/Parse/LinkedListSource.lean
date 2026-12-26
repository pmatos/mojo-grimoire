/-!
The text of the type of linked lists (#2061), in the language itself, with the
names of `MojoGrimoire.Parse.libraryStructs`: `K` stands for the type of the
elements, `Links` for the linked list itself and `Maybe` for an optional
element. A list holds the elements in order. They stay in their nodes, so the
methods move an element only on its way in or out.
-/

namespace MojoGrimoire.Parse

/-- What every linked list has. -/
def linkedListSource : String := "
struct Links:
    var _entries: List[K]

    def __init__(out self):
        self._entries = List[K]()

    @staticmethod
    def _of(var elements: List[K]) -> Links:
        var result = Links()
        result._entries = elements^
        return result^

    def __len__(self) -> Int:
        return len(self._entries)

    def __bool__(self) -> Bool:
        return len(self._entries) != 0

    def get_nth(ref self, index: Int) -> ref [self._entries[0]] K:
        return self._entries[index]

    def append(mut self, var value: K):
        var placed = value^
        self._entries._put(len(self._entries), placed^)

    def prepend(mut self, var value: K):
        var given = value^
        var placed = given^
        self._entries._put(0, placed^)

    def insert(mut self, idx: Int, var elem: K):
        if idx == 0:
            self.prepend(elem^)
            return
        if idx != len(self._entries):
            self._checked(idx)
        var placed = elem^
        self._entries._put(idx, placed^)

    def _taken(mut self, i: Int) -> K:
        var value = self._entries._take(i)
        var given = value^
        return given^

    def _next(mut self) -> K:
        return self._taken(0)

    def pop(mut self) raises -> K:
        if len(self._entries) == 0:
            raise Error(\"Pop on empty list.\")
        return self._taken(len(self._entries) - 1)

    def pop(mut self, i: Int) -> K:
        self._checked(i)
        return self._taken(i)

    def maybe_pop(mut self) -> Maybe:
        if len(self._entries) == 0:
            return None
        return self._taken(len(self._entries) - 1)

    def maybe_pop(mut self, i: Int) -> Maybe:
        self._checked(i)
        return self._taken(i)

    def _checked(self, i: Int):
        ref element = self._entries[i]

    def deinit_with(deinit self, _ends: def(var K) thin -> None):
        for _ in range(len(self._entries)):
            _ends(self._taken(0))

    def _deinitRead(deinit self, _ends: def(K) thin -> None):
        for _ in range(len(self._entries)):
            _ends(self._taken(0))

    def clear(mut self):
        self._entries.clear()

    def reverse(mut self):
        for i in range(len(self._entries)):
            self._entries._put(i, self._entries._take(len(self._entries) - 1))

    def extend(mut self, var other: Links):
        for i in range(len(other._entries)):
            self._entries._put(len(self._entries), other._entries._take(0))
"

/-- What a linked list has whose elements can be copied. -/
def copiedLinkedListSource : String := "
struct Links:
    def __init__(out self, *, copy: Links):
        self._entries = List[K]()
        for i in range(len(copy._entries)):
            var value = copy._entries[i].copy()
            var placed = value^
            self._entries._put(i, placed^)
"

/-- What a linked list has whose elements can be compared. -/
def equalLinkedListSource : String := "
struct Links:
    def __contains__(self, value: K) -> Bool:
        for i in range(len(self._entries)):
            if self._entries[i] == value:
                return True
        return False

    def __eq__(self, other: Links) -> Bool:
        if len(self._entries) != len(other._entries):
            return False
        for i in range(len(self._entries)):
            if self._entries[i] != other._entries[i]:
                return False
        return True

    def __ne__(self, other: Links) -> Bool:
        return not self.__eq__(other)

    def count(self, value: K) -> Int:
        var n = 0
        for i in range(len(self._entries)):
            if self._entries[i] == value:
                n += 1
        return n

    def index(self, value: K) raises -> Int:
        for i in range(len(self._entries)):
            if self._entries[i] == value:
                return i
        raise Error(\"ValueError: Given element is not in linked list\")
"

/-- What a linked list has whose elements can be written. -/
def writtenLinkedListSource : String := "
struct Links:
    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(\"[\")
        for i in range(len(self._entries)):
            if i > 0:
                writer._writeOne(\", \")
            writer._writeOne(self._entries[i])
        writer._writeOne(\"]\")
"

end MojoGrimoire.Parse
