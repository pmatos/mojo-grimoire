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


def use2(t: T, u: T):
    print("use2", t.n, u.n)


def main():
    var x = T(3)
    var y = T(4)
    print("s")
    var t = x^
    x = y^
    y = t^
    print("m")
    use2(x, y)
    print("e")
