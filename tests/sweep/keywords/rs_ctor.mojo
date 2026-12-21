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


def bad(n: Int) raises -> Int:
    print("raise", n)
    raise Error("x")


@fieldwise_init
struct P:
    var a: T
    var b: T
    var c: Int


def main():
    try:
        var p = P(b=T(2), a=T(1), c=bad(3))
        print(p.c)
    except:
        print("h")
