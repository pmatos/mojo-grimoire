@fieldwise_init
struct D(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, *, copy: Self):
        print("dcopy", copy.n)
        self.n = copy.n + 100

    def __init__(out self, *, deinit move: Self):
        print("dmove", move.n)
        self.n = move.n + 10

    def __deinit__(deinit self):
        print("ddel", self.n)


struct C(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        print("conv", n)
        self.n = n

    @implicit
    def __init__(out self, d: D):
        print("convd", d.n)
        self.n = d.n

    def __init__(out self, a: Int, b: Int):
        print("two", a, b)
        self.n = a + b

    def __init__(out self, *, copy: Self):
        print("ccopy", copy.n)
        self.n = copy.n + 100

    def __init__(out self, *, deinit move: Self):
        print("cmove", move.n)
        self.n = move.n + 10

    def __deinit__(deinit self):
        print("cdel", self.n)


def ovt(a: C, b: Int):
    print("ovt C Int")


def ovt(a: C, b: C):
    print("ovt C C")


def main():
    ovt(C(1), 1)
