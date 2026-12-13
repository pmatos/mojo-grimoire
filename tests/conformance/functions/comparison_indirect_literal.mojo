def inc(x: Int) -> Int:
    return x + 1


@fieldwise_init
struct P(Equatable, Movable):
    var x: Int

    def __eq__(self, g: List[Int]) -> Bool:
        return g[0] == 2


def main():
    var a = P(1)
    var h = inc
    print(a == [h(1)])
