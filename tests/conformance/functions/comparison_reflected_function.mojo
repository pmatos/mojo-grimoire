def inc(x: Int) -> Int:
    return x + 1


@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(self, g: def(Int) thin -> Int) -> Bool:
        return g(self.x) == 2


def main():
    var a = P(1)
    print(inc == a)
    var f = inc
    print(f == a, a == inc)
