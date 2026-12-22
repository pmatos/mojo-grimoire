from std.hash import Hasher


struct KE(ImplicitlyCopyable, Hashable, Equatable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __eq__(self, other: Self) -> Bool:
        print("eq", self.n, other.n)
        return self.n % 10 == other.n % 10

    def __hash__[H: Hasher](self, mut hasher: H):
        print("hash", self.n)
        (self.n % 10).__hash__(hasher)


def main() raises:
    var a = {KE(1), KE(2)}
    var b = {KE(2), KE(3)}
    print("--or"); _ = a | b
    print("--and"); _ = a & b
    print("--sub"); _ = a - b
    print("--xor"); _ = a ^ b
    print("--le"); print(a <= b)
    print("--eq"); print(a == b)
    print("--disj"); print(a.isdisjoint(b))
    print("--rem"); a.discard(KE(1))
    print("--add"); a.add(KE(2))
