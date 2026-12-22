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

    def f(var self, k: Int) -> Int:
        print("f", self.n)
        return k

    def g(var self, d: T) -> T:
        print("g", self.n, d.n)
        return self^

    def h(var self, var d: T):
        print("h", self.n, d.n)


struct B(Movable):
    var a: T
    var b: T

    def __init__(out self, n: Int):
        self.a = T(n)
        self.b = T(n + 1)


def main():
    var x = T(1)
    var y = B(5)
    x.h(y.a)
    print("end")
