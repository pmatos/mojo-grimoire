def inc(x: Int) -> Int:
    return x + 1


@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(out result: Bool, self, g: def(Int) thin -> Int):
        result = g(self.x) == 2


def main():
    var a = P(1)
    var h: def(Int) thin -> Int = inc
    print(h == a)
