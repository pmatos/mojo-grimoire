struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(self, i: Int) raises -> Int:
        print("get", i)
        if i == 1:
            raise Error("g")
        return i

    def __setitem__(mut self, i: Int, v: Int) raises:
        print("set", i, v)
        if v == 1:
            raise Error("s")


def f(var a: T, k: Int):
    print("f", a.n, k)


def f2(k: Int, var a: T):
    print("f2", k, a.n)


def f3(j: Int, k: Int):
    print("f3", j, k)


def mk(var a: T) -> Int:
    print("mk", a.n)
    return a.n


def add(a: Int, b: Int) -> Int:
    return a + b


def main():
    var g = G(0)
    var t = T(1)
    try:
        var xs: List[Int] = [mk(T(3)), g[1], mk(T(4))]
        print(t.n)
    except:
        print("handler")
    print("end")
