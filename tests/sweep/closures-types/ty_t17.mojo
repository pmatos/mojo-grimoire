struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def usem(t: M):
    print("use", t.n)


def ap[F: def() & Copyable](f: F):
    var g = f.copy()
    g()


def main():
    var x = M(1)
    def g() {var x^}:
        usem(x)
    ap(g)
