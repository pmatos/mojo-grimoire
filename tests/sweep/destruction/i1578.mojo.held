struct W(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct D(Movable):
    var w: W
    var u: W

    def __init__(out self):
        self.w = W(4)
        self.u = W(5)


def main():
    var a = W(1)
    var d = D()
    d.w = a
    var k = (d.w.n + 0) + d.u.n
    print(k)
