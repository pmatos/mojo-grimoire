@fieldwise_init
struct A(Copyable, Movable):
    var x: Int

    def f(self):
        var b = B(1)
        b.m(1)
        print(zz)


@fieldwise_init
struct B(Copyable, Movable):
    var x: Int

    def m(self, a: Nope):
        pass


def main():
    pass
