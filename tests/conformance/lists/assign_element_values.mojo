struct T(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("del T", self.n)


@fieldwise_init
struct W(Movable):
    var k: Int

    def make(self, v: Int) -> T:
        print("make", self.k, v)
        return T(self.k + v)


def f(a: T, b: T) -> T:
    print("f", a.n, b.n)
    return T(9)


def main():
    var hs: List[T] = [T(7), T(8)]
    var w = W(10)
    print("constructor")
    hs[0] = T(5)
    print("method")
    hs[1] = w.make(1)
    print("temporaries")
    hs[0] = f(T(1), T(2))
    print("transfer")
    var u = T(3)
    hs[1] = u^
    print(hs[0].n, hs[1].n)
