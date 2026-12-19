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


def use2(t: T, u: T):
    print("use2", t.n, u.n)


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def check(b: Bool) raises:
    print("check", b)
    if b:
        raise Error("boom")


def g(b: Bool):
    var x = T(1)
    var y = T(2)
    print("g")
    try:
        use2(x, mk(4))
        check(b)
        use(y)
    except:
        print("caught")
    print("after")
    print("end")


def main():
    g(True)
    print("--")
    g(False)
