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


def pick(c: Bool, ref a: C, ref b: C) -> ref[a, b] C:
    if c:
        return a
    return b


struct W(Movable):
    var a: In
    var z: C
    var e: In
    var b: C

    def __init__(out self, var a: In, var z: C, var e: In, var b: C):
        self.a = a^
        self.z = z^
        self.e = e^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop")

    def m(deinit self):
        ref r = pick(True, self.a.x, self.b)
        ref s = pick(True, self.e.x, self.z)
        print("r", s.id, r.id)
        print("tail")


def main():
    var w = W(In(C(1), C(2)), C(4), In(C(5), C(6)), C(3))
    w^.m()
    print("end")
