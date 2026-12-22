struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def e(n: Int) -> Int:
    print("e", n)
    return n


@fieldwise_init
struct P(Movable):
    var a: T


def f(c: Bool):
    var x = T(1)
    var y = T(2)
    var p = P(x if c else y)
    print("e", p.a.n)


def main():
    f(True)
    print("--")
    f(False)
