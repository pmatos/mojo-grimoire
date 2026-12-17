struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct R(RegisterPassable):
    var k: Int

    def __init__(out self, k: Int):
        self.k = k

    def m(self, x: Int, var c: C):
        print("m", x, c.n)


struct O(Movable):
    var r: R
    var d: C

    def __init__(out self):
        self.r = R(5)
        self.d = C(3)


struct S(Movable):
    var a: C
    var b: C
    var o: O

    def __init__(out self):
        self.a = C(1)
        self.b = C(2)
        self.o = O()

    def go(deinit self):
        self.o.r.m(self.a.n, self.b)


def main():
    var s = S()
    s^.go()
