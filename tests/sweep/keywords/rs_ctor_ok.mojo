struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n * 10

    def __deinit__(deinit self):
        print("del", self.n)


def e(n: Int) -> Int:
    print("e", n)
    return n


@fieldwise_init
struct P:
    var a: T
    var b: T
    var c: Int


def main():
    var x = T(7)
    var p = P(c=e(3), b=x, a=T(1))
    print(p.c, x.n)
