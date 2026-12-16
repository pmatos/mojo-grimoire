@fieldwise_init
struct T(Movable):
    var n: Int

    def __radd__(self, o: List[Int]) -> Int:
        return o[0]


@fieldwise_init
struct U(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> T:
        print("getU")
        return T(i)

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


@fieldwise_init
struct X(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> List[Int]:
        print("getX")
        return [i, i]

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def main():
    var u = U(1)
    var x = X(1)
    print(x[0] + u[0])
