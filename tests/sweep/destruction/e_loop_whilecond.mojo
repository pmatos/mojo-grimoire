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


def pos(t: T) -> Bool:
    print("pos", t.n)
    return t.n > 0


def g(b: Bool):
    var x = T(1)
    var y = T(2)
    print("g")
    while pos(x) and x.n < 3:
        x.n += 1
        print("it", x.n)
    print("after")
    print("end")


def main():
    g(True)
    print("--")
    g(False)
