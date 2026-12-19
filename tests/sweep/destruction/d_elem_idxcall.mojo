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


def ix(n: Int) -> Int:
    print("ix", n)
    return n


def main():
    var ws = [T(3), T(4)]
    print("s")
    ws[ix(0)] = mk(5)
    print("m")
    use(ws[1])
    print("e")
