struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)

    def eaten(deinit self):
        print("eaten", self.id)

    def bump(mut self):
        self.id += 100


def sink(var c: C):
    print("sink", c.id)

struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop")

    def absorb(self, var c: C, deinit o: Self):
        print("absorb", c.id, o.a.id, o.b.id)
        print("tail")


def main():
    var v = W(C(10), C(20))
    var w = W(C(1), C(2))
    v.absorb(C(3), w^)
    print("end")
