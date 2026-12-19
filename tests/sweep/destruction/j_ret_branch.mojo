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


def flag(b: Bool) -> Bool:
    print("flag", b)
    return b


def f(b: Bool) -> T:
    var u = T(1)
    var v = T(2)
    if flag(b):
        return u
    return v


def main():
    var x = f(True)
    print("s")
    use(x)
    var y = f(False)
    print("s2")
    use(y)
    print("e")
