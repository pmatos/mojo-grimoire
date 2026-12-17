@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def pick(ref a: C, ref b: C) -> ref [a, b] C:
    return b


def h(var x: C):
    print("h", x.n)


def go(var a: C):
    var b = C(2)
    h(pick(a, b))


def main():
    go(C(1))
