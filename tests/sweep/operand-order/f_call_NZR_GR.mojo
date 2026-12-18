struct R(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("get", k)
        return k * 10

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


struct Z(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("zget", k)
        return 0

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


def peek(k: Int) -> Int:
    print("peek", k)
    return 0


def show(a: Int, b: Int):
    print(a, b)


@fieldwise_init
struct Two(Movable):
    var a: Int
    var b: Int


struct M(Movable):
    def __init__(out self):
        pass

    def two(self, a: Int, b: Int) -> Int:
        print(a, b)
        return a + b


def grow(mut xs: List[Int]) -> Int:
    xs.append(9)
    print("grow", len(xs))
    return 0

def main():
    var n = 7
    var z = Z()
    var xs: List[Int] = [0]
    show(n[z[xs[0]]], grow(xs))
    print(len(xs))
