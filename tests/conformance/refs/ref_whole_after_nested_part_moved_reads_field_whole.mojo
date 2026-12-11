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


def take(var c: C):
    print("take", c.id)


def look(x: In):
    print("look", x.y.id)


def f():
    var w = W(In(C(1), C(2)), C(3))
    take(w.a.x^)
    ref r = w
    look(r.a)
    w.a.x = C(5)
    print("tail")


def main():
    f()
    print("end")
