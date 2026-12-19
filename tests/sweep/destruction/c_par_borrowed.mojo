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


def f(a: T, b: T):
    var c = T(3)
    print("f")
    use3(b, c, a)
    print("g")


def main():
    var x = T(1)
    var y = T(2)
    f(x, y)
    print("e")
