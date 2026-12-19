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


def main():
    var s = R(T(1))
    print("go")
    ref y = s[0]
    y.n += 100
    print("in", y.n)
    print("after")
    print("then", s.t.n)
    print("end")
