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
struct S(Movable):
    var t: T

    def __getitem__(self, i: Int) -> T:
        print("get")
        return self.t

    def __setitem__(mut self, i: Int, var v: T):
        print("set", v.n)
        self.t = v^


def fm(mut a: T):
    print("in", a.n)
    a.n += 100


def main():
    var s = S(T(1))
    print("go")
    fm(s[0])
    print("after")
    print("then", s.t.n)
    print("end")
