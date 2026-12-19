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


def use3(t: T, u: T, v: T):
    print("use3", t.n, u.n, v.n)


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def main():
    var x = T(5)
    var y = T(6)
    print("s")
    use3(mk(1), y, mk(2))
    print("m")
    use(x)
    print("e")
