@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, a: Int) -> ref [a] Int:
        return a


def g():
    var s = S(1)
    print(s.m(3))


def main():
    var x: Int = True
