struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)

    def choose(ref self, ref other: C, c: Bool) -> ref[self, other] C:
        if c:
            return self
        return other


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


def show(c: C):
    print(c.id)


def first(ref a: C, b: C) -> ref[a] C:
    print("b", b.id)
    return a


struct W(Movable):
    var a: In
    var b: C

    def __init__(out self, var a: In, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop")

    def m(deinit self):
        show(self.a.x.choose(self.b, True))

    def via_alias(deinit self):
        ref x = self.a.x
        ref y = self.b
        show(pick(True, x, y))

    def one_origin(deinit self):
        show(first(self.b, self.a.x))


def main():
    var w = W(In(C(1), C(2)), C(3))
    w^.m()
    var x = W(In(C(4), C(5)), C(6))
    x^.via_alias()
    var y = W(In(C(7), C(8)), C(9))
    y^.one_origin()
    print("end")
