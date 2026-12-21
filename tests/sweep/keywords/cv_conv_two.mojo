def e(n: Int) -> Int:
    print("e", n)
    return n


struct C:
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        print("conv", n)
        self.n = n

    def __deinit__(deinit self):
        print("delc", self.n)


def f(a: C, b: C):
    print("call", a.n, b.n)


def main():
    f(b=e(3), a=e(1))
