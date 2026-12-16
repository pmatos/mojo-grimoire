@fieldwise_init
struct T(Movable):
    var n: Int

    def __radd__(self, o: List[Int]) -> Int:
        return o[0]


@fieldwise_init
struct U(Movable):
    var n: Int

    def __getitem__(mut self, i: Int) -> T:
        self.n += 1
        return T(i)

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def main():
    var u = U(1)
    print([u.n, 1] + u[0], u.n)
    var w = U(1)
    print([w.n, 1] + w[0])
