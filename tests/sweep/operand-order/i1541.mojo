struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del C", self.n)


@fieldwise_init
struct A(Movable):
    var v: Int

    def __getitem__(self, var c: C) -> Int:
        return c.n

    def __setitem__(mut self, var c: C, x: Int):
        self.v = x


def main():
    var a = A(1)
    var c = C(11)
    print([c.n, 1], a[c^])
