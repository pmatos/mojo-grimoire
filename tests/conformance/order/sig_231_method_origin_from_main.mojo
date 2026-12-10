@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, a: Int) -> ref [a] Int:
        return a


def main():
    var s = S(1)
    print(s.m(3))
    var x: Int = True
