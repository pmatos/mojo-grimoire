struct C(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("drop", self.v)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^


def held_case():
    var w = W(C(10), C(20))
    w.a = C(30)
    var y0 = C(0)
    var y1 = C(1)
    var y2 = C(2)
    print(w.b.v)
    print(y0.v)
    print(y1.v)
    print(y2.v)


def held_ref_case():
    var w = W(C(10), C(20))
    w.a = C(30)
    var y0 = C(0)
    var y1 = C(1)
    var y2 = C(2)
    ref x = w
    print(x.b.v)
    ref r0 = y0
    print(r0.v)
    ref r1 = y1
    print(r1.v)
    ref r2 = y2
    print(r2.v)


def multi_alias_case():
    var w = W(C(10), C(20))
    w.a = C(15)
    ref x = w
    ref y = x
    print(y.b.v)
    w.a = C(30)
    print(w.b.v)


def part_return_case():
    var w = W(C(10), C(20))
    w.a = C(15)
    print(w.b.v)
    return


def main():
    held_case()
    held_ref_case()
    multi_alias_case()
    part_return_case()
