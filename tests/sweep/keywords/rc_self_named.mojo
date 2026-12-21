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


struct Q:
    var n: Int

    def __init__(out self, n: Int):
        print("Q", n)
        self.n = n

    def __deinit__(deinit self):
        print("delQ")

    def m(self, a: T, b: Int):
        print("m", self.n, a.n, b)


def main():
    Q.m(b=e(2), a=T(1), self=Q(9))
