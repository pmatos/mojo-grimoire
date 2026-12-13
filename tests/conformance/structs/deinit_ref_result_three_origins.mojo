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


def pick3(c: Int, ref u: C, ref v: C, ref w: C) -> ref[u, v, w] C:
    if c == 0:
        return u
    if c == 1:
        return v
    return w


struct W(Movable):
    var a: In
    var b: C
    var z: C

    def __init__(out self, var a: In, var b: C, var z: C):
        self.a = a^
        self.b = b^
        self.z = z^

    def __deinit__(deinit self):
        print("wdrop")

    def m(deinit self):
        ref r = pick3(0, self.z, self.a.x, self.b)
        print("start")
        print("r", r.id)
        print("tail")


def main():
    var w = W(In(C(1), C(2)), C(3), C(4))
    w^.m()
    print("end")
