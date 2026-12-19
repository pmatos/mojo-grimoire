struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def fv(var a: T):
    print("in", a.n)


struct H(Movable):
    var t: T
    var u: T

    def __init__(out self, a: Int, b: Int):
        self.t = T(a)
        self.u = T(b)

    def split(deinit self) -> T:
        fv(self.t^)
        return self.u^


def main():
    var h = H(1, 2)
    print("go")
    var y = h^.split()
    print("in", y.n)
    print("end")
