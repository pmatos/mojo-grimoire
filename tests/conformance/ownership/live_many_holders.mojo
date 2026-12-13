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


def many_case():
    var w0 = W(C(0), C(30))
    w0.a = C(70)
    var w1 = W(C(1), C(31))
    w1.a = C(71)
    var w2 = W(C(2), C(32))
    w2.a = C(72)
    print(w0.b.v)
    print(w1.b.v)
    print(w2.b.v)


def many_ref_case():
    var w0 = W(C(0), C(30))
    w0.a = C(70)
    var w1 = W(C(1), C(31))
    w1.a = C(71)
    var w2 = W(C(2), C(32))
    w2.a = C(72)
    ref r0 = w0
    print(r0.b.v)
    ref r1 = w1
    print(r1.b.v)
    ref r2 = w2
    print(r2.b.v)


def main():
    many_case()
    many_ref_case()
