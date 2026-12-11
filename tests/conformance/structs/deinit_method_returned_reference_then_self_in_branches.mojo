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
def same(ref a: C) -> ref[a] C:
    return a


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def m(deinit self, c: Bool):
        if not c:
            ref r = same(self.b)
            print("y", r.id, self.a.id)
        else:
            ref r = self
            print("x", r.a.id, r.b.id)
        print("tail")


def main():
    var w = W(C(1), C(2))
    w^.m(False)
    var v = W(C(3), C(4))
    v^.m(True)
    print("end")
