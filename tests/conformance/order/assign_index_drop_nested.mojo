struct D(Copyable):
    var k: Int

    def __init__(out self, k: Int):
        self.k = k

    def __deinit__(deinit self):
        print("del", self.k)


def rd(d: D) -> Int:
    return 0


def f(k: Int) -> Int:
    print("f", k)
    return k


def main():
    var d = D(1)
    var ys: List[Int] = [0, 1]
    var xs: List[Int] = [1, 2]
    xs[ys[f(rd(d))]] = f(7)
    print(xs[0])
