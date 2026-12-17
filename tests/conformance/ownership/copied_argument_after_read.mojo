struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del C", self.n)


def iv(a: Int, var c: C):
    print("iv", a, c.n)


def main():
    var g = C(1)
    var c = C(11)
    iv(g.n, c)
