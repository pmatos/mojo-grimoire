def inc(x: Int) -> Int:
    return x + 1


@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(self, g: def(Int) thin -> Int, out result: Bool):
        result = g(self.x) == 2


def main():
    var a = P(1)
    var b = a == inc
    print(b)
    var c = inc == a
    print(c)
