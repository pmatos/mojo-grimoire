struct H(Equatable, Hashable, ImplicitlyCopyable):
    var n: Int
    var m: Int
    def __init__(out self, n: Int): self.n = n; self.m = 2


struct G(Equatable, Hashable, ImplicitlyCopyable):
    var n: Int8
    var s: String
    def __init__(out self): self.n = 1; self.s = "a"


struct J(Equatable, Hashable, ImplicitlyCopyable):
    def __init__(out self): pass


def main() raises:
    print(hash(H(1)), hash(G()), hash(J()), hash((1, 2)), hash((1, "a")))
