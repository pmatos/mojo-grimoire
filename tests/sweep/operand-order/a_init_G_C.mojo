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


def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


@fieldwise_init
struct Two(Movable):
    var a: Int
    var b: Int


def main():
    var k = 1
    var r = R()
    var p = Two(r[k], bump(k))
    print(p.a, p.b)
    print("k", k)
