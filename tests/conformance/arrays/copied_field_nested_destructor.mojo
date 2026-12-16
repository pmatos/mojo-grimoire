struct D(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del D")


struct N1(ImplicitlyCopyable, RegisterPassable):
    var f: D

    def __init__(out self, n: Int):
        self.f = D(n)


def bump(mut r: N1):
    r.f.n += 1


def val(r: N1) -> Int:
    return r.f.n


@fieldwise_init
struct M(Movable):
    var v: Int

    def __getitem__(self, mut r: N1) -> Int:
        bump(r)
        print("get", val(r))
        return val(r)

    def __setitem__(mut self, mut r: N1, v: Int):
        self.v = v


@fieldwise_init
struct P(Movable):
    var r: N1
    var k: Int


def vt(var r: N1, k: Int):
    print("vt", val(r), k)


def main():
    var m = M(1)
    var q = N1(1)
    var p = P(q, m[q])
    print(val(p.r), p.k)
    print("after")
