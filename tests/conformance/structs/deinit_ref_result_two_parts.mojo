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
    var e: In

    def __init__(out self, var a: In, var e: In):
        self.a = a^
        self.e = e^

    def __deinit__(deinit self):
        print("wdrop")

    def m(deinit self):
        ref r = pick(True, self.e.x, self.a.x)
        print("start")
        print("r", r.id)
        print("tail")


def main():
    var w = W(In(C(1), C(2)), In(C(3), C(4)))
    w^.m()
    print("end")
