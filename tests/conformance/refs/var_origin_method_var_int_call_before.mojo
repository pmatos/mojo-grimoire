def main():
    var s = S(1)
    print(s.m(3))
    var b: Bool = 6


@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, var a: Int) -> ref [a] Int:
        return a
