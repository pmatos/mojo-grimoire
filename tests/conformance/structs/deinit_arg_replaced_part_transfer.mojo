struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)

    def absorb(self, deinit o: Self):
        print("absorb", self.id, o.id)


struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop", self.a.id, self.b.id)


def main():
    var w = W(C(1), C(2))
    w.a = C(5)
    print("set")
    var c = C(7)
    c.absorb(w.a^)
    print("mid")
    w.a = C(3)
    print("end", w.a.id)
