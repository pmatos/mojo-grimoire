struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


struct T(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("tget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("tset", i, v)
        self.a = v


struct D(Movable):
    var v: Int

    def __init__(out self):
        self.v = 0

    def __del__(deinit self):
        print("del D")


def inc(mut x: Int, y: Int):
    print("inc", x, y)
    x += y


def main():
    var s = S()
    var t = T()
    var d = D()
    inc(s[d.v], 1)
    print("mid", s.a)
    var e = D()
    inc(t[e.v], 2)
    print("end", t.a)
