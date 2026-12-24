from std.hash import Hasher


struct K(Hashable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __hash__[H: Hasher](self, mut hasher: H) raises:
        print("hash", self.n)
        self.n.__hash__(hasher)


def main():
    print(hash(K(1)) == hash(K(1)))
    print("end")
