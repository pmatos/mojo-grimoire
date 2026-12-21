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

    def bump(mut self):
        self.n += 10


@fieldwise_init
struct S(Movable):
    var a: T
    var b: Int


def main():
    var x = T(1)
    var s = S(T(2), 3)
    print("s")
    s.a = x
    print("e", x.n)
