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


def r(t: T) -> T:
    print("r", t.n)
    return T(t.n + 10)


def main():
    var p = P(T(3), T(4))
    var a = T(5)
    print("s")
    p.a = r(a)
    print("m")
    use(p.a)
    use(a)
    print("e")
