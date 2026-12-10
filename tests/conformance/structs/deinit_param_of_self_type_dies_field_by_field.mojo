struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)

    def eaten(deinit self):
        print("eaten", self.id)

struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop", self.a.id, self.b.id)

    def absorb(self, deinit o: Self):
        print("absorb", self.a.id, o.a.id, o.b.id)


def main():
    var v = W(C(10), C(20))
    var w = W(C(1), C(2))
    w.a = C(5)
    v.absorb(w^)
    print("end")
