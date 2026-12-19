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


def use(t: T):
    print("use", t.n)


struct X(Movable):
    var a: T
    var b: T

    def __init__(out self, var a: T, var b: T):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("xdel", self.a.n, self.b.n)

    def show(self):
        print("show", self.a.n, self.b.n)

    def done(deinit self) -> T:
        print("m1")
        use(self.a)
        return self.b^


def main():
    var x = X(T(1), T(2))
    print("s")
    var t = x^.done()
    print("m")
    use(t)
    print("e")
