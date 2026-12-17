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


def take(var c: C):
    print("take", c.id)


struct W(Movable):
    var a: In
    var b: C

    def __init__(out self, var a: In, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop")

    def m(deinit self):
        print("x", self.a.x.id)
        self.a.x = C(9)
        take(self.a.x^)
        print("tail", self.b.id)


def main():
    var w = W(In(C(1), C(2)), C(3))
    w^.m()
    print("end")
