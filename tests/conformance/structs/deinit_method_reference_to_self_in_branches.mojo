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

    def m(deinit self, c: Bool):
        ref r = self
        print("start")
        if c:
            print("x", r.a.x.id)
        else:
            print("b", r.b.id)
        print("tail")


def main():
    var w = W(In(C(1), C(2)), C(3))
    w^.m(True)
    var v = W(In(C(11), C(12)), C(13))
    v^.m(False)
    print("end")
