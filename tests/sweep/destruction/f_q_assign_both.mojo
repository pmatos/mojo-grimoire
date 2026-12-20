struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def show(self):
        print("show", self.n)

    def bump(mut self):
        self.n += 100
        print("bump", self.n)

    def pair(self, o: T):
        print("pair", self.n, o.n)


@fieldwise_init
struct P(Movable):
    var a: T
    var b: T


@fieldwise_init
struct Q(Movable):
    var p: P
    var c: T


def use(t: T):
    print("use", t.n)


def flag(b: Bool) -> Bool:
    print("flag", b)
    return b


def g(b: Bool):
    var q = Q(P(T(1), T(2)), T(3))
    print("g")
    if flag(b):
        q.p = P(T(5), T(6))
    else:
        q.p = P(T(8), T(9))
    print("after")
    q.p.a = T(7)
    use(q.p.a)
    print("end")


def main():
    g(True)
    print("--")
    g(False)
