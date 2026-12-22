struct V(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __init__(out self, *, deinit move: Self):
        print("move", move.n)
        self.n = move.n + 1000

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def usev(t: V):
    print("use", t.n)


def inc1(n: Int) -> Int:
    return n + 1


def main():
    var x = V(1)
    def f() {var x}:
        usev(x)
    var g = f
    var h = f if inc1(1) == 2 else g
    h()
    print("end")
