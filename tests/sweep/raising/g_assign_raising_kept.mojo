struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del C", self.n)


def mk(n: Int) raises -> C:
    print("mk", n)
    if n > 5:
        raise Error("bad")
    return C(n)


def mkok(n: Int) -> C:
    print("mkok", n)
    return C(n)


@fieldwise_init
struct P(Movable):
    var a: List[C]


def main():
    var p = P([C(1)])
    var l = [C(3)]
    try:
        p.a[0] = mk(2)
        l[0] = mk(4)
        p.a[0] = mkok(7)
        l[0] = mk(9)
    except err:
        print("caught", err)
    print("after", len(p.a), p.a[0].n, l[0].n)
