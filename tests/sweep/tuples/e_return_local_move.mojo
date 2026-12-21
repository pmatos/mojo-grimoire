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
    var t = (M(1), M(2))
    print("in")
    return t^


def main():
    var t = f()
    print("e", t[0].n)
