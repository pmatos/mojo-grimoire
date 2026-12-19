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


def use3(t: T, u: T, v: T):
    print("use3", t.n, u.n, v.n)


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def f(var a: T):
    var b = T(3)
    print("f")
    use3(b, a, mk(7))
    print("g")


def main():
    f(T(1))
    print("e")
