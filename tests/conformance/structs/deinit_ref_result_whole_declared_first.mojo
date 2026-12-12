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
    var b: C
    var a: In

    def __init__(out self, var b: C, var a: In):
        self.b = b^
        self.a = a^

    def __deinit__(deinit self):
        print("wdrop")

    def m(deinit self):
        ref r = pick(True, self.a.x, self.b)
        print("start")
        print("r", r.id)
        print("tail")


def main():
    var w = W(C(3), In(C(1), C(2)))
    w^.m()
    print("end")
