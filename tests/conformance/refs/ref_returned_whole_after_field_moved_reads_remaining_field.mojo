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

def take(var c: C):
    print("take", c.id)


def same(ref a: C) -> ref[a] C:
    return a


def wsame(ref w: W) -> ref[w] W:
    return w


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def m(deinit self):
        print("m")


def f():
    var w = W(C(1), C(2))
    ref r = wsame(w)
    take(w.b^)
    print("a", r.a.id)
    w.b = C(5)


def main():
    f()
    print("end")
