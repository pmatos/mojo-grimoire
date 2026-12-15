# A literal inside a literal argument reads its places once every argument is
# evaluated, so they stay alive until then, though a later argument also
# reads them for the last time.
struct G(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def bump(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def read(g: G) -> Int:
    return g.n


def second(a: List[List[Int]], b: Int) -> Int:
    print(a)
    return b


def main():
    var g = G(1)
    print(second([[1], [g.n]], bump(g)))
    var h = G(5)
    var y: List[Int] = [[h.n], second([[h.n]], read(h))]
    print(y)
    var k = G(7)
    _: List[List[Int]] = [[k.n], [second([[k.n], [2]], read(k))]]
    print("end")
