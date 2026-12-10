@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(a: Int):
        pass


def main():
    var s = S(1)
    s.m(1)
    print(zz)
