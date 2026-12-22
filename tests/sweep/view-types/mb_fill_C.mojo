struct C(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var xs: List[C] = [C(1), C(2)]
    print("go")
    xs[0:1].fill(C(5))
    print("mid")
    print(xs[0].n)
