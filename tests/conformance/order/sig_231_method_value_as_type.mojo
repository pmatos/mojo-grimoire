@fieldwise_init
struct P(Copyable, Movable):
    var x: Int


@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, P: Int, q: P):
        pass


def main():
    var s = S(1)
    s.m(1, P(2))
    print(zz)
