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
    var xs: List[C] = [C(1)]
    var a = xs[0:]
    print("go")
    xs.append(a[0].copy())
    print("mid")
    print(len(xs))
