struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del T", self.n)
    def __add__(self, o: T) -> T:
        print("add")
        return T(self.n + o.n)
    def __bool__(self) -> Bool:
        print("bool", self.n)
        return self.n > 0


struct M(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del M", self.n)
    def __bool__(self) -> Bool:
        return self.n > 0


struct S(Movable):
    var f: M
    def __init__(out self, n: Int):
        self.f = M(n)


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def make(r: T) -> T:
    return T(r.n + 10)


def mkm(n: Int) -> M:
    print("mkm", n)
    return M(n)


def pick(ref a: M) -> ref [a] M:
    return a


def main():
    var i = 0
    while i < 2:
        var _ = mk(i)
        print("body", i)
        i += 1
    if i == 2:
        var _ = mk(9)
    print("end")
