def inc(x: Int) -> Int:
    return x + 1


@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(self, g: def(Int) thin -> Int) raises -> Bool:
        return g(self.x) == 2


def main():
    var a = P(1)
    print(a == a)
    print(a.__eq__(a))
