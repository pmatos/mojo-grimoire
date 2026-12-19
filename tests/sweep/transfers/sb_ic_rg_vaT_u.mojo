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
struct R(Movable):
    var t: T

    def __getitem__(ref self, i: Int) -> ref[self] T:
        print("get")
        return self.t


def fv(var a: T):
    print("in", a.n)


def main():
    var s = R(T(1))
    print("go")
    fv(s[0]^)
    print("after")
    print("then", s.t.n)
    print("end")
