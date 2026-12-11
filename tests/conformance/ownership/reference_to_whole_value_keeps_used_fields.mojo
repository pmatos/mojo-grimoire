struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct In(Movable):
    var x: C
    var y: C

    def __init__(out self, var x: C, var y: C):
        self.x = x^
        self.y = y^


struct W(Movable):
    var a: In
    var b: C

    def __init__(out self, var a: In, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop")


def f(var w: W):
    ref r = w
    print("x", r.a.x.id)
    w.b = C(7)
    print("tail")


def g():
    var w = W(In(C(21), C(22)), C(23))
    ref r = w
    print("gx", r.a.x.id)
    w.b = C(27)
    print("gtail")


def h(var w: W):
    ref r = w.a
    print("hx", r.x.id)
    w.a.x = C(39)
    print("htail")


def main():
    f(W(In(C(1), C(2)), C(3)))
    g()
    h(W(In(C(31), C(32)), C(33)))
    print("end")
