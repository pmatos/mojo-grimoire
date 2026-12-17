@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f(var x: C, var y: C, z: List[Int]):
    print("f", x.n, y.n, z[0], z[1])


def main():
    var a = C(1)
    var b = C(2)
    f(a, b, [a.n, b.n])
