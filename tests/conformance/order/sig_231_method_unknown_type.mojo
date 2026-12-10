@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, a: Nope):
        pass


def main():
    var s = S(1)
    s.m(3)
    print(zz)
