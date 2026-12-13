@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct W(Movable):
    var v: Int

    def __getitem__(self, i: Int) -> Int:
        print("getitem", i)
        return self.v

    def __setitem__(mut self, i: Int, x: Int):
        self.v = x


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def take(var b: List[Int]) -> Int:
    return b[0]


def main():
    var g = G(1)
    var w = W(5)
    var b: List[Int] = [1]
    print([b[0]], w[g.n], take(b^))
    print("after")
