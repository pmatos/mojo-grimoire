struct R(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> Int:
        print("get", i)
        return self.n + i

    def __setitem__(mut self, i: Int, v: Int):
        print("set", i, v)


def num(n: Int) -> Int:
    print("num", n)
    return n


def f(a: Int, b: Int, c: Int):
    print(a, b, c)

def main():
    var r = R(0)
    var xs: List[Int] = [1, 2, 3]
    f(r[0], len(xs[2:9]), num(8))
