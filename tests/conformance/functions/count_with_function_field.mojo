def inc(x: Int) -> Int:
    return x + 1


def twice(x: Int) -> Int:
    return x * 2


@fieldwise_init
struct Op(Copyable, Equatable, Movable):
    var f: def(Int) thin -> Int

    def __eq__(self, other: Self) -> Bool:
        return self.f(1) == other.f(1)


def main():
    var a: List[Op] = [Op(inc), Op(twice)]
    print(a.count(Op(inc)))
