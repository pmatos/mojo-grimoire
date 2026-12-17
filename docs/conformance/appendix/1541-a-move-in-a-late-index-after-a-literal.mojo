@fieldwise_init
struct C(Movable):
    var n: Int


@fieldwise_init
struct A(Movable):
    var n: Int

    def __getitem__(self, var c: C) -> Int:
        return c.n

    def __setitem__(mut self, var c: C, v: Int):
        self.n = v


def main():
    var a = A(1)        # __getitem__(self, var c: C), and a setter
    var c = C(11)
    print([c.n, 1], a[c^])
