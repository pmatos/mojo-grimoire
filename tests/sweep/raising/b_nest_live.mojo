struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def use(t: T):
    print("use", t.n)


def f_r(x: T) raises -> Int:
    print("f_r", x.n)
    raise Error("f")


def h(var x: T, k: Int):
    print("h", x.n, k)


def main():
    try:
        var o = T(9)
        var a = T(1)
        h(T(5), f_r(a))
        use(a)
        use(o)
    except:
        print("handler")
    print("end")
