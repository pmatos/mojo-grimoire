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


def zc(mut k: Int) -> Int:
    k += 1
    print("zc", k)
    return 0


def grow(mut xs: List[Int]) -> Int:
    xs.append(9)
    print("grow", len(xs))
    return 5


def main():
    var k = 1
    var n = 7
    var r = R()
    var z = Z()
    var xs: List[Int] = [0]
    n[z[k]][0] += bump(k)
    print(n)
    print("k", k, len(xs))
