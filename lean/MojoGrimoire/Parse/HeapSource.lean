/-!
The text of the type of heaps (#2061), in the language itself, with the names
of `MojoGrimoire.Parse.libraryStructs`: `K` stands for the type of the
elements and `Heap` for the heap itself. A list holds the tree from its root
down, each element before its two children. While an element looks for its
place it is out of the list, whose other elements then stand one place
earlier behind the free place.
-/

namespace MojoGrimoire.Parse

/-- What every heap has. -/
def heapSource : String := "
struct Heap:
    var _entries: List[K]

    def __init__(out self):
        self._entries = List[K]()

    @staticmethod
    def _sized(capacity: Int) -> Heap:
        var result = Heap()
        result._entries.reserve(capacity)
        return result^

    def __len__(self) -> Int:
        return len(self._entries)

    def _up(mut self, start: Int):
        var free = start
        var value = self._entries._take(free)
        var held = value^
        while free > 0 and self._entries[(free - 1) // 2] < held:
            var parent = (free - 1) // 2
            var above = self._entries._take(parent)
            var moved = above^
            var lower = moved^
            self._entries._put(free - 1, lower^)
            free = parent
        var placed = held^
        self._entries._put(free, placed^)

    def _down(mut self) -> Int:
        var free = 0
        var value = self._entries._take(0)
        var held = value^
        while 2 * free + 1 <= len(self._entries):
            var child = 2 * free + 1
            if child + 1 <= len(self._entries):
                if not (self._entries[child] < self._entries[child - 1]):
                    child += 1
            var below = self._entries._take(child - 1)
            var moved = below^
            var higher = moved^
            self._entries._put(free, higher^)
            free = child
        var placed = held^
        self._entries._put(free, placed^)
        return free

    def push(mut self, var elem: K):
        self._entries.append(elem^)
        self._up(len(self._entries) - 1)

    def pop(mut self) -> K:
        var last = self._entries.pop()
        if len(self._entries) != 0:
            var held = last^
            var first = self._entries._take(0)
            last = first^
            var placed = held^
            self._entries._put(0, placed^)
            self._up(self._down())
        return last^

    def peek(self) -> ref [self._entries[0]] K:
        return self._entries[0]

    def clear(mut self):
        self._entries.clear()
"

end MojoGrimoire.Parse
