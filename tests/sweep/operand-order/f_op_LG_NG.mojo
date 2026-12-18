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


def show(a: Int, b: Int):
    print(a, b)


def two_mut(mut a: Int, b: Int):
    print(a, b)
    a += 1


def two_ref(ref a: Int, b: Int):
    print(a, b)


@fieldwise_init
struct H(Movable):
    var n: Int


def grow(mut xs: List[Int]) -> Int:
    xs.append(0)
    xs.append(0)
    xs.append(0)
    print("grow", len(xs))
    return 5


def show3(a: Int, b: Int, c: Int):
    print(a, b, c)


def main():
    var k = 1
    var n = 7
    var z = Z()
    var r = R()
    print([r[k]] + n[z[k]])
    print("k", k)
