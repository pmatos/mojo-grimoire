struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def get(ref c: C) -> ref [c] Int:
    print("get")
    return c.n


struct S(Movable):
    var k: Int
    var w: C
    var u: C

    def __init__(out self):
        self.k = 4
        self.w = C(0)
        self.u = C(2)

    def go(deinit self):
        print(self.k[self.w.n], get(self.u))


def main():
    var s = S()
    s^.go()
