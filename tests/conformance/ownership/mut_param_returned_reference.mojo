struct Res(Movable):
    var id: Int
    var go: Bool

    def __init__(out self, id: Int, go: Bool):
        print("init", id)
        self.id = id
        self.go = go

    def __deinit__(deinit self):
        print("drop", self.id)


def peek(r: Res) -> Int:
    print("peek", r.id)
    return r.id


def side(k: Int) -> Int:
    print("side", k)
    return k


def make(k: Int) -> Res:
    print("make", k)
    return Res(k, True)


struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("init C", n)
        self.n = n

    def __deinit__(deinit self):
        print("drop C", self.n)


def same(ref c: C) -> ref [c] C:
    print("same", c.n)
    return c


def copied(mut b: C) -> C:
    print("copied", b.n)
    return same(b)


def through(mut b: C) -> ref [b] C:
    print("through", b.n)
    return same(b)


def main():
    var b = C(1)
    var x = copied(b)
    print("x", x.n, b.n)
    ref y = through(b)
    print("y", y.n, b.n)
    print("end")
