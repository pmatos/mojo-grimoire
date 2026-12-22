from std.collections import Set
from std.hash import Hasher


struct K(ImplicitlyCopyable, Hashable, Equatable):
    var n: Int

    def __init__(out self, n: Int):
        print("newk", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copyk", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("delk", self.n)

    def __eq__(self, other: Self) -> Bool:
        return self.n % 10 == other.n % 10

    def __hash__[H: Hasher](self, mut hasher: H):
        (self.n % 10).__hash__(hasher)


def ss() -> Set[K]:
    return {K(1)}


def main():
    print(K(1) in ss())
    print("end")
