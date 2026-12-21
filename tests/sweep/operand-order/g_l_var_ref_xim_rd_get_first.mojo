struct M(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        print("get", len(xs))
        return 0

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        print("set", v)
        self.a = v


def two(a: Int, b: Int):
    print(a, b)


def inca(mut a: Int, b: Int):
    a += 1
    print(a, b)


def idr(ref x: Int) -> ref[x] Int:
    return x


def f(a: Int) -> Int:
    return a


struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, var i: List[Int]) -> Int:
        print("sget", len(i))
        return self.a

    def __setitem__(mut self, ref i: List[Int], v: Int):
        print("sset", len(i), v)
        self.a = v


def run():
    var m = M()
    var s = S()
    var ys: List[Int] = [4, 6]
    two(m[ys], s[[ys[0], m[ys]]])
    print(len(ys))


def main():
    run()
