struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct T(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> Int:
        print("getT")
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        pass

    def __deinit__(deinit self):
        print("del T")


struct U(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: List[Int]) -> Int:
        print("getU")
        return self.n

    def __setitem__(mut self, i: List[Int], v: Int):
        pass

    def __deinit__(deinit self):
        print("del U")


def ci(var c: C, x: Int):
    print("ci", c.n, x)


def main():
    var a = C(1)
    var b = C(2)
    var t = T(3)
    var u = U(4)
    ci(a, u[[b.n, t[a.n]]])
