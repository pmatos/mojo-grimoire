def g(s: S):
    s.m(3)
    var x: Int = True


def main():
    pass


@fieldwise_init
struct S(Copyable, Movable):
    var x: Int
    var x: Int

    def m(self, a: Nope):
        pass
