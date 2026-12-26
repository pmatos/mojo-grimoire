from std.collections import Set, Counter
from std.reflection import reflect
from std.hash import Hasher, hash, DefaultHasher, DefaultHashBuilder, HasherBuilder


struct Hs(Defaultable, Hasher):
    var n: UInt64

    def __init__(out self):
        self.n = 0

    def update(mut self, value: ImmSpan[Byte, _]):
        self.n += UInt64(len(value))

    def _update_with_simd(mut self, value: SIMD[_, _]):
        self.n += 3

    def finish(self) -> UInt64:
        return self.n


struct Loud(Defaultable, Hasher):
    var n: UInt64

    def __init__(out self):
        print("new")
        self.n = 0

    def update(mut self, value: ImmSpan[Byte, _]):
        print("bytes", len(value))

    def _update_with_simd(mut self, value: SIMD[_, _]):
        print("number", value)
        self.n += 1

    def finish(self) -> UInt64:
        print("end")
        return self.n


struct Dies(Defaultable, Hasher):
    def __init__(out self):
        print("new")

    def __deinit__(deinit self):
        print("del")

    def update(mut self, value: ImmSpan[Byte, _]):
        pass

    def _update_with_simd(mut self, value: SIMD[_, _]):
        pass

    def finish(self) -> UInt64:
        return 1


struct NoDef(Hasher):
    def __init__(out self, n: Int):
        pass

    def update(mut self, value: ImmSpan[Byte, _]):
        pass

    def _update_with_simd(mut self, value: SIMD[_, _]):
        pass

    def finish(self) -> UInt64:
        return 1


@fieldwise_init
struct NH(Copyable):
    var n: Int


def count[H: Defaultable & Hasher & Deinitable](xs: List[Int]) raises -> Dict[Int, Int, DefaultHashBuilder[H]]:
    var d = Dict[Int, Int, DefaultHashBuilder[H]]()
    for x in xs:
        d[x] = d.get(x, 0) + 1
    return d^


def total(d: Dict[Int, Int, DefaultHashBuilder[Hs]]) -> Int:
    var n = 0
    for e in d.items():
        n += e.value
    return n


def tot(s: Set[Int, DefaultHashBuilder[Hs]]) -> Int:
    return len(s)


struct Holder:
    var d: Dict[String, Int, DefaultHashBuilder[Hs]]

    def __init__(out self):
        self.d = {}


struct Same(Defaultable, Hasher):
    def __init__(out self):
        pass

    def update(mut self, value: ImmSpan[Byte, _]):
        pass

    def _update_with_simd(mut self, value: SIMD[_, _]):
        pass

    def finish(self) -> UInt64:
        return 5


def f(x: Int) -> Int:
    print("f", x)
    return x


def take(d: Dict[Int, Int]):
    pass


@fieldwise_init
struct Key(Copyable, Hashable, Equatable):
    var n: Int


def show(d: Dict[Int, Int, DefaultHashBuilder[DefaultHasher]]) -> Int:
    return len(d)


def anyd[K: KeyElement, V: Copyable & Deinitable, H: Defaultable & Hasher & Deinitable](d: Dict[K, V, DefaultHashBuilder[H]]) -> Int:
    return len(d)


def main() raises:
    var a = String("one two")
    var s: Set[type_of(a.strip()), DefaultHashBuilder[Hs]] = {a.strip("o"), a.strip("e")}
    var t: Set[type_of(a.strip()), DefaultHashBuilder[Hs]] = {a.strip("o")}
    print(len(s - t), len(s & t), t <= s)
