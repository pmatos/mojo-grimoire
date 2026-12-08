@fieldwise_init
struct S(Copyable, Movable):
    var v: Int

    def __add__(mut self, o: T) -> Int:
        return self.v + o.w


@fieldwise_init
struct T(Copyable, Movable):
    var w: Int

    def __radd__(self, o: S) -> Int:
        return o.v * 100 + self.w


def pick(ref a: Int, ref s: S) -> ref [a, s] S:
    return s


def main():
    var k = 7
    var s = S(1)
    print(pick(k[0], s) + T(2))
