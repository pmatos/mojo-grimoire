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


def use(t: T):
    print("use", t.n)


def use2(t: T, u: T):
    print("use2", t.n, u.n)


def main():
    var p = P(T(1), T(2))
    print("s")
    var y = p.a^
    var z = p.b^
    p.b = T(6)
    p.a = T(5)
    print("m")
    use2(y, z)
    use(p.a)
    print("e")
