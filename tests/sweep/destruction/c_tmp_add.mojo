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


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def count(t: T) -> Int:
    print("count", t.n)
    return t.n


def main():
    var x = T(5)
    print("s")
    print(count(mk(1)) + count(mk(2)))
    print("e")
