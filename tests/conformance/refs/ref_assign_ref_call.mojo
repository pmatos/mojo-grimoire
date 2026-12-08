struct T(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("drop", self.n)


struct P(Movable):
    var a: T
    var b: T

    def __init__(out self, var a: T, var b: T):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("pdrop")


def make(k: Int) -> T:
    print("make", k)
    return T(k)


def pick(ref a: T, ref b: T, first: Bool) -> ref [a, b] T:
    if first:
        return a
    return b


def from_read(ref x: T) -> T:
    print("from_read", x.n)
    return T(x.n + 100)


def main():
    var p = P(make(1), make(2))
    ref f = pick(p.a, p.b, True)
    f = from_read(p.b)
