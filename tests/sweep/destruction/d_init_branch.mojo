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


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def flag(b: Bool) -> Bool:
    print("flag", b)
    return b


def main():
    var x: T
    if flag(True):
        x = mk(5)
    else:
        x = mk(6)
    print("m")
    use(x)
    print("e")
