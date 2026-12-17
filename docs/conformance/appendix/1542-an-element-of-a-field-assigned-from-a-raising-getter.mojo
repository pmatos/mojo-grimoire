@fieldwise_init
struct C(ImplicitlyCopyable):
    var id: Int

    def __deinit__(deinit self):
        print("del", self.id)


@fieldwise_init
struct P(Movable):
    var a: List[C]


@fieldwise_init
struct W(Movable):
    var n: Int

    def __getitem__(self, i: Int) raises -> C:
        raise Error("no")

    def __setitem__(mut self, i: Int, v: C):
        self.n = v.id


def main():
    var w = W(1)        # __getitem__ raises, and W has a setter
    var p = P([C(1)])
    try:
        p.a[0] = w[0]
    except err:
        print("caught", err)
