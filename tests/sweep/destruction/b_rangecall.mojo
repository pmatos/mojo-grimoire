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


def count(t: T) -> Int:
    print("count", t.n)
    return t.n


def main():
    var x = T(1)
    print("s")
    for i in range(count(x) + 1):
        print("i", i)
    print("e")
