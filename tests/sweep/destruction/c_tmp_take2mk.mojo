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


def take2(var t: T, var u: T):
    print("take2", t.n, u.n)


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def main():
    var x = T(5)
    print("s")
    take2(mk(1), mk(2))
    print("e")
