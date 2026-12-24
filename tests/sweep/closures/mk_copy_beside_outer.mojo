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


def main():
    var x = V(1)

    def f() {imm}:
        var y = V(2)

        def g() {var y, imm x}:
            print("g", x.n, y.n)

        g()

    f()
    print("end")
