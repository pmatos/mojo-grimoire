def grow(mut xs: List[Int]) -> Int:
    xs.clear()
    return 1


def two_mut(mut a: Int, b: Int):
    a += b


struct R(Movable):
    var a: Int

    def __init__(out self):
        self.a = 3

    def __getitem__(self, k: Int) -> Int:
        print("get", k)
        return self.a

    def __setitem__(mut self, k: Int, v: Int):
        print("set", k, v)
        self.a = v


def f(mut a: Int, mut xs: List[Int]):
    a += 5
    xs.clear()


def main():
    var n = 3
    var xs: List[Int] = [0]
    var r = R()
    f(r[xs[0]], xs)
    print(n, len(xs))
