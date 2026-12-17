@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def pick(ref a: C, ref b: C) -> ref [a, b] C:
    return b


def f(var x: C, i: Int):
    print("f", x.n, i)


struct S(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> Int:
        print("get")
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def main():
    var a = C(1)
    var b = C(2)
    var s = S(5)
    f(pick(a, b), s[0])
