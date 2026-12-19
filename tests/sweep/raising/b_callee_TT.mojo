struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def use(t: T):
    print("use", t.n)


def f(var x: T, var y: T, k: Int) raises:
    print("call", x.n, y.n, k)
    raise Error("f")


def main():
    try:
        var o = T(9)
        var a = T(1)
        var b = T(2)
        f(T(3), T(4), 0)
        use(a)
        use(b)
        use(o)
    except:
        print("handler")
    print("end")
