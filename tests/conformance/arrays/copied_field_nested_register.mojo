struct Q(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


struct N2(ImplicitlyCopyable, RegisterPassable):
    var f: Q

    def __init__(out self, n: Int):
        self.f = Q(n)


def bump(mut r: N2):
    r.f.n += 1


def val(r: N2) -> Int:
    return r.f.n


@fieldwise_init
struct M(Movable):
    var v: Int

    def __getitem__(self, mut r: N2) -> Int:
        bump(r)
        print("get", val(r))
        return val(r)

    def __setitem__(mut self, mut r: N2, v: Int):
        self.v = v


@fieldwise_init
struct P(Movable):
    var r: N2
    var k: Int


def vt(var r: N2, k: Int):
    print("vt", val(r), k)


def main():
    var m = M(1)
    var q = N2(1)
    var p = P(q, m[q])
    print(val(p.r), p.k)
    print("after")
