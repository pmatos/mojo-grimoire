struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct S(Movable):
    var t: T

    def __init__(out self):
        self.t = T(1)

    def __getitem__(self, i: Int) -> T:
        print("get", i)
        return self.t

    def __setitem__(mut self, i: Int, v: T):
        print("set", i, v.n)
        self.t = v


def bump(mut t: T):
    t.n += 10
    print("bump", t.n)


def main():
    var s = S()
    bump(s[0])
    print("after", s.t.n)
