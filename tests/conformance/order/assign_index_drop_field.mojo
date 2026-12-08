struct D(Copyable):
    var k: Int

    def __init__(out self, k: Int):
        self.k = k

    def __deinit__(deinit self):
        print("del", self.k)


struct P(Movable):
    var xs: List[Int]

    def __init__(out self, var xs: List[Int]):
        self.xs = xs^


def rd(d: D) -> Int:
    return 0


def f(k: Int) -> Int:
    print("f", k)
    return k


def main():
    var d = D(1)
    var p = P([1, 2])
    p.xs[rd(d)] = f(7)
    print(p.xs[0])
