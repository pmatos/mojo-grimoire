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
    var x = T(1)
    var z = T(2)
    print("s")
    var p = P(T(5), T(6))
    ref y = p.b
    print("m")
    use(y)
    print("m2")
    use2(x, z)
    print("e")
