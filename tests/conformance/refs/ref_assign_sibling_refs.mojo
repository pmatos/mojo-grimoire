struct T(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("drop", self.n)


def make(k: Int) -> T:
    print("make", k)
    return T(k)


def from_read(ref x: T) -> T:
    print("from_read", x.n)
    return T(x.n + 100)


def side(k: Int) -> Bool:
    print("side", k)
    return k == 0


def branches(k: Int):
    var a = make(1)
    var b = make(2)
    if side(k):
        ref r = a
        r = from_read(b)
    else:
        ref r = b
        print("else")
        r = from_read(a)


def main():
    branches(0)
    print("--")
    branches(1)
