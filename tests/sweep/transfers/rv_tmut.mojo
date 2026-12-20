struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def get(self) -> Int:
        return self.n

    def __deinit__(deinit self):
        print("del", self.n)


struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def tee(self) -> T:
        return T(self.n)

    def __deinit__(deinit self):
        print("cdel", self.n)


@fieldwise_init
struct Q(ImplicitlyCopyable, RegisterPassable):
    var n: Int


def fi() -> Int:
    return 3


def fb() -> Bool:
    return True


def ft() -> T:
    return T(4)


def fq() -> Q:
    return Q(4)


def gen[U: Copyable](a: U) -> U:
    return a.copy()


def main():
    var x = T(1)
    var c = C(2)
    var k = 7
    var s = String("ab")
    var l = [1, 2]
    ref y = x.copy()
    y.n = 10
    print(y.n, x.n)
    print("end", x.n, c.n, k, s, len(l))
