struct D(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __del__(deinit self):
        print("del", self.v)


def idx(d: D) -> Int:
    print("idx")
    return 0


def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


def show(a: Int, b: Int):
    print(a, b)


def two_ref(ref a: Int, b: Int):
    print(a, b)


def take(var a: Int, b: Int):
    print(a, b)


def showl(a: List[Int], b: Int):
    print(len(a), a[0], b)


@fieldwise_init
struct H(Movable):
    var a: Int
    var b: Int

    def m(self, a: Int, b: Int):
        print("m", a, b)


def main():
    var n = 7
    var m = 0
    var k = 1
    var h = H(1, 2)
    var d = D(0)
    show(n[m[d.v]], bump(k))
    print("end", k)
