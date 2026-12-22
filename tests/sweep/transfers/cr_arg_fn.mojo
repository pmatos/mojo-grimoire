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


def first(ref x: B) -> ref[x] T:
    print("first")
    return x.a


def two(var a: T, var b: T):
    print("two", a.n, b.n)


def main():
    var x = B(1)
    var y = B(3)
    two(first(x), y.a)
    print("end")
