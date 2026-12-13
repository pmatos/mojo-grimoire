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


struct Out(Movable):
    var i: In
    var z: C

    def __init__(out self, var i: In, var z: C):
        self.i = i^
        self.z = z^


def pick(c: Bool, ref a: C, ref b: C) -> ref[a, b] C:
    if c:
        return a
    return b


struct W(Movable):
    var a: Out
    var e: In

    def __init__(out self, var a: Out, var e: In):
        self.a = a^
        self.e = e^

    def __deinit__(deinit self):
        print("wdrop")

    def m(deinit self):
        ref r = pick(True, self.a.i.x, self.e.x)
        print("start")
        print("r", r.id)
        print("tail")


def main():
    var w = W(Out(In(C(1), C(2)), C(9)), In(C(5), C(6)))
    w^.m()
    print("end")
