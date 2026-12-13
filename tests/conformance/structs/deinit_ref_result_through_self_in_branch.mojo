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
    var b: C

    def __init__(out self, var a: In, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop")

    def m(deinit self):
        ref outer = self
        if outer.b.id == 3:
            ref r = pick(True, outer.a.x, outer.b)
            print("start")
            print("r", r.id)
            print("tail")
        else:
            ref r = outer.a
            print(r.x.id)


def main():
    var w = W(In(C(1), C(2)), C(3))
    w^.m()
    print("end")
