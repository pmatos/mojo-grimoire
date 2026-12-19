struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def show(self):
        print("show", self.n)

    def bump(mut self):
        self.n += 100
        print("bump", self.n)

    def pair(self, o: T):
        print("pair", self.n, o.n)


struct W(Movable):
    var a: T
    var b: T

    def __init__(out self, var a: T, var b: T):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdel", self.a.n, self.b.n)


def use(t: T):
    print("use", t.n)


def main():
    var w = W(T(1), T(2))
    print("s")
    var y = w.a^
    w.a = T(5)
    use(y)
    print("m")
    use(w.b)
    print("e")
