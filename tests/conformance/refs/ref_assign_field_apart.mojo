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


struct Q(Movable):
    var p: P
    var c: T

    def __init__(out self, var p: P, var c: T):
        self.p = p^
        self.c = c^

    def __deinit__(deinit self):
        print("qdrop")


def make(k: Int) -> T:
    print("make", k)
    return T(k)


def from_read(ref x: T) -> T:
    print("from_read", x.n)
    return T(x.n + 100)


def from_p(ref x: P) -> T:
    print("from_p", x.a.n)
    return T(x.a.n + 200)


def from_two(ref x: T, ref y: T) -> T:
    print("from_two", x.n, y.n)
    return T(x.n + y.n + 300)


def main():
    print("-- sibling field")
    var p = P(make(1), make(2))
    ref f = p.a
    f = from_read(p.b)
    print("-- same field")
    var q = P(make(3), make(4))
    ref g = q.a
    g = from_read(q.a)
    print("-- whole struct")
    var r = P(make(5), make(6))
    ref h = r.a
    h = from_p(r)
    print("-- nested sibling field")
    var s = Q(P(make(7), make(8)), make(9))
    ref i = s.p.a
    i = from_read(s.p.b)
    print("-- nested other field")
    ref j = s.p.b
    j = from_read(s.c)
