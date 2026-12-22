struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def f() -> Tuple[M, M]:
    return (M(1), M(2))


def main():
    print("s")
    var a, b = f()
    print("e", a.n, b.n)
