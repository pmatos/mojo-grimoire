def inc(x: Int) -> Int:
    return x + 1


@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(self, g: List[def(Int) thin -> Int]) -> Bool:
        return g[0](self.x) == 2


def main():
    var a = P(1)
    print(a == [inc])
    print([inc] == a, a.__eq__([inc]))
