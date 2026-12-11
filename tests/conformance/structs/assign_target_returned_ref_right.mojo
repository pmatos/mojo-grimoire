struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def pick(ref a: T, ref b: T, f: Bool) -> ref [a, b] T:
    print("pick", a.n, b.n)
    if f:
        return a
    return b


def main():
    var a = T(1)
    var b = T(5)
    b = pick(a, b, False)
    print("b", b.n)
