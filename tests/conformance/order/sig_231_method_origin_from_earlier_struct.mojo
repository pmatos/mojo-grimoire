@fieldwise_init
struct A(Copyable, Movable):
    var x: Int

    def f(self):
        var b = B(1)
        print(b.m(1))
        var x: Int = True


@fieldwise_init
struct B(Copyable, Movable):
    var x: Int

    def m(self, a: Int) -> ref [a] Int:
        return a


def main():
    pass
