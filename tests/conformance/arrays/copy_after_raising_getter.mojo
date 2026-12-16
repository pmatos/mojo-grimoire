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


def show(a: List[Int], var c: C):
    print(len(a), c.n)


def main():
    var w = W(1)
    var c = C(2)
    try:
        show([w[0], 7], c)
    except err:
        print("caught", err)
