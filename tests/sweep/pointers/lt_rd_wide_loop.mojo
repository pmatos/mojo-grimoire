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


def rd(t: T):
    print("rd", t.n)


def main():
    var a = T(1)
    var b = T(2)
    var p: Pointer[T, origin_of(a, b)] = Pointer(to=a)
    print(p[].n)
    print("x")
    p = Pointer(to=b)
    print("y")
    for _ in range(1):
        rd(p[])
    print("z")
