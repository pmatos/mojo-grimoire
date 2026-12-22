struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def take(var m: M):
    print("take", m.n)


def main():
    var xs: List[Tuple[M, M]] = []
    xs.append((M(1), M(2)))
    xs.append((M(3), M(4)))
    print("s")
    for var a, b in xs^:
        take(a^)
        print("in", b.n)
    print("e")
