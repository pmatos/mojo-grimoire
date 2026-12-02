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


struct A(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("init A", n)
        self.n = n

    def __deinit__(deinit self):
        print("drop A", self.n)

    def __add__(self, o: A) -> A:
        print("add", self.n, o.n)
        return A(self.n + o.n)

    def dup(self) -> A:
        print("dup", self.n)
        return A(self.n * 10)

    def times(self, k: Int) -> A:
        print("times", self.n, k)
        return A(self.n * k)


def same(r: Res) -> Res:
    print("same", r.id)
    return Res(r.id + 100, r.go)


def view(ref c: C) -> ref [c] C:
    print("view", c.n)
    return c


def main():
    var s = Res(1, True)
    ref r = s
    r = same(r)
    print("s", s.id)
    var xs: List[Res] = [make(2)]
    ref l = xs
    print("mid")
    l = [make(side(3))]
    print("xs", xs[0].id)
    var c = C(4)
    var d = C(5)
    ref q = c
    print("mid")
    q = view(d)
    print("c", c.n, d.n)
    var a = A(1)
    var b = A(2)
    ref o = a
    print("mid")
    o = o.dup()
    print("mid")
    o = o + b
    print("mid")
    o = b + o
    print("mid")
    o = b.times(o.n)
    print("a", a.n, b.n)
    print("mid")
    o = b + b
    print("end", a.n)
