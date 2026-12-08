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


def from_read(ref x: T) -> T:
    print("from_read", x.n)
    return T(x.n + 100)


def main():
    print("-- next element")
    var l: List[T] = [T(10), T(20)]
    ref r = l[0]
    r = from_read(l[1])
    print("-- same element")
    var m: List[T] = [T(30), T(40)]
    ref s = m[0]
    s = from_read(m[0])
