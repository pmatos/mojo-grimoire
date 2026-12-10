struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop")

    def h1(deinit self):
        ref r = self.a
        print("x", r.id, self.b.id)
        print("tail")


def main():
    var w1 = W(C(1), C(2))
    w1^.h1()
    print("end")
