@fieldwise_init
struct C(ImplicitlyCopyable, Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del C", self.n)


@fieldwise_init
struct W(Movable):
    var n: Int

    def __getitem__(self, i: Int) raises -> Int:
        raise Error("bad")

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def show(var c: C, var d: C, b: Int):
    print(c.n, d.n, b)


def main():
    var w = W(1)
    var c = C(2)
    try:
        show(c, C(5), w[0])
    except err:
        print("caught", err)
    print(c.n)
