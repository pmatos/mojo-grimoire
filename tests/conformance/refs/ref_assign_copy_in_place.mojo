struct C(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("cinit", n)
        self.n = n

    def __deinit__(deinit self):
        print("cdel", self.n)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdel")


def from_param(var d: C):
    var c = C(1)
    ref q = c
    print("mid")
    q = d.copy()


def from_local():
    var c = C(1)
    var d = C(2)
    ref q = c
    print("mid")
    q = d.copy()


def from_field():
    var w = W(C(1), C(2))
    var d = C(3)
    ref q = w.a
    print("mid")
    q = d.copy()


def sibling_field():
    var w = W(C(1), C(2))
    ref q = w.a
    print("mid")
    q = w.b.copy()


def main():
    from_param(C(5))
    print("--")
    from_local()
    print("--")
    from_field()
    print("--")
    sibling_field()
