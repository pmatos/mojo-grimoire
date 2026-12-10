@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, a: Int, a: Int):
        pass


def main():
    var s = S(1)
    S.m(s, zz, 1)
