struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del C", self.n)


@fieldwise_init
struct W(Movable):
    var v: Int

    def __getitem__(self, i: Int) raises -> C:
        raise Error("bad")

    def __setitem__(mut self, i: Int, x: C):
        self.v = i


@fieldwise_init
struct P(Movable):
    var a: List[C]


def main():
    var w = W(1)
    var p = P([C(1)])
    try:
        p.a[0] = w[0]
    except err:
        print("caught", err)
    print("after")
