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


def f() -> Int:
    var u = T(1)
    var v = T(2)
    print("f")
    return u.n + v.n


def main():
    var x = f()
    print("s", x)
    print("e")
