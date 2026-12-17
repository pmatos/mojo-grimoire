struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct Q(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(ref self, i: Int) -> ref [self] Int:
        print("getQ")
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        pass

    def __deinit__(deinit self):
        print("del Q")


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


def main():
    var a = C(1)
    var q = Q(2)
    var t = T(3)
    var r = [a.n, q[0], t[0]]
    print(r)
