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


def r(t: T) -> T:
    print("r", t.n)
    return T(t.n + 10)


def f(var ws: List[T], var a: T):
    print("f")
    ws[0] = r(a)
    print("g")


def main():
    f([T(3), T(4)], T(1))
    print("e")
