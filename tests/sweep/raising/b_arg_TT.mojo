struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def use(t: T):
    print("use", t.n)


def f(var x: T, var y: T, k: Int):
    print("call", x.n, y.n, k)


def main():
    try:
        var o = T(9)
        var a = T(1)
        var b = T(2)
        f(T(3), T(4), bad())
        use(a)
        use(b)
        use(o)
    except:
        print("handler")
    print("end")
