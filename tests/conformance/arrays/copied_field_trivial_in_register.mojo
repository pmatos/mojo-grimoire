@fieldwise_init
struct T(TrivialRegisterPassable):
    var n: Int


struct N4(ImplicitlyCopyable, RegisterPassable):
    var f: T

    def __init__(out self, n: Int):
        self.f = T(n)


def bump(mut r: N4):
    r.f.n += 1


def val(r: N4) -> Int:
    return r.f.n


@fieldwise_init
struct M(Movable):
    var v: Int

    def __getitem__(self, mut r: N4) -> Int:
        bump(r)
        print("get", val(r))
        return val(r)

    def __setitem__(mut self, mut r: N4, v: Int):
        self.v = v


@fieldwise_init
struct P(Movable):
    var r: N4
    var k: Int


def vt(var r: N4, k: Int):
    print("vt", val(r), k)


def main():
    var m = M(1)
    var q = N4(1)
    var p = P(q, m[q])
    print(val(p.r), p.k)
    print("after")
