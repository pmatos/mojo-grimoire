from std.ffi import c_int, external_call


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


def g[T: TrivialRegisterPassable](x: Int) -> T:
    return external_call["labs", T](x)


def main():
    print(g[Int](-4))
