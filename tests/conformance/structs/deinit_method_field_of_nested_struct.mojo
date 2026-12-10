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
        print("wdrop", self.a.id, self.b.id)

struct V(Movable):
    var w: W
    var c: C
    var n: Int

    def __init__(out self, var w: W, var c: C):
        self.w = w^
        self.c = c^
        self.n = 4

    def __deinit__(deinit self):
        print("vdrop")

    def consume(deinit self):
        print("consume", self.c.id, self.n)
        print("mid")
        print("w", self.w.a.id)


def main():
    var v = V(W(C(1), C(2)), C(3))
    v^.consume()
    print("end")
