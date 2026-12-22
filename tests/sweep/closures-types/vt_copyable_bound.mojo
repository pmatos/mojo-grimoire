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


def apc[F: def() & Copyable](f: F):
    print("apc")
    var g = f.copy()
    g()
    print("cpa")


def main():
    var l = List[Int](length=2, fill=3)
    def f() {var l^}:
        print(len(l))
    apc(f)
