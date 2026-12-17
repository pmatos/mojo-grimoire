struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct X(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("xdrop")

    def m1(deinit self):
        print("m1", self.a.id)
        self = X(C(5), C(6))
        print("tail", self.b.id)

    def m2(deinit self):
        print("m2")
        self = X(C(5), C(6))
        print("tail")


def main():
    var x1 = X(C(1), C(2))
    x1^.m1()
    print("--")
    var x2 = X(C(1), C(2))
    x2^.m2()
    print("end")
