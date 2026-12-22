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

    def get(ref self) -> ref[self] T:
        print("get")
        return self.a


def main():
    var x = B(1)
    var xs = List[T]()
    xs.append(T(7))
    xs[0] = x.get()
    print(xs[0].n, x.b.n)
    print("end")
