struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)


struct B(Movable):
    var a: T
    var b: T

    def __init__(out self, n: Int):
        self.a = T(n)
        self.b = T(n + 1)


def pick(ref a: T, ref b: T) -> ref[a, b] T:
    print("pick")
    return a


def main():
    var x = B(1)
    var xs = List[T]()
    xs.append(T(7))
    xs.append(T(8))
    xs[0] = pick(x.a, xs[1])
    print(xs[0].n)
    print("end")
