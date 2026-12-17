@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def pick(ref a: C, ref b: C) -> ref [a, b] C:
    return b


def f(var x: C, y: List[Int]):
    print("f", x.n, y[0])


def main():
    var a = C(1)
    var b = C(2)
    f(pick(a, b), [7])
