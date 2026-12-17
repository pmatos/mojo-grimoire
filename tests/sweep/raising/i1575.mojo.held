struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct H(Movable):
    var u: C
    var v: C

    def __init__(out self, n: Int):
        self.u = C(n)
        self.v = C(n + 1)


def main():
    var k = 7
    var h = H(20)
    try:
        print(h.u.n)
        print("mid")
        if k == 7:
            raise Error("x")
        print("after")
    except:
        print("handler")
        h.u = C(70)
    print("end")
