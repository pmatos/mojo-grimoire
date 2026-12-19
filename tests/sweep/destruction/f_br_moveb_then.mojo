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


def take(var t: T):
    print("take", t.n)


def flag(b: Bool) -> Bool:
    print("flag", b)
    return b


def g(b: Bool):
    var p = P(T(1), T(2))
    print("g")
    if flag(b):
        take(p.b^)
        p.b = T(5)
    else:
        use(p.b)
    print("after")
    use(p.a)
    print("end")


def main():
    g(True)
    print("--")
    g(False)
