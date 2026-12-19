struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


@fieldwise_init
struct W(Movable):
    var t: T

    def __init__(out self, a: Int, deinit o: Self):
        self.t = T(a)
        print("init", a)


def main():
    var w = W(T(1))
    print("go")
    var v = W(2, w^)
    print("in", v.t.n)
    print("end")
