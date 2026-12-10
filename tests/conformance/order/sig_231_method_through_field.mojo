@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, a: Nope):
        pass


@fieldwise_init
struct W(Copyable, Movable):
    var s: S


def main():
    var w = W(S(1))
    w.s.m(1)
    print(zz)
