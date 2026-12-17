@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f(x: Int, var y: C):
    print("f", x, y.n)


def main():
    var a = C(1)
    var b = C(2)
    var g = f
    g(a.n, b)
