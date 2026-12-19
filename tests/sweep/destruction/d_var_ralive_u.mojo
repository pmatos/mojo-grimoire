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


def r(t: T) -> T:
    print("r", t.n)
    return T(t.n + 10)


def main():
    var x = T(3)
    var a = T(5)
    print("s")
    x = r(a)
    print("m")
    use(x)
    use(a)
    print("e")
