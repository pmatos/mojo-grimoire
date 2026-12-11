struct C(Movable):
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


def main():
    var w = W(C(1), C(2))
    var c1 = 0
    while c1 < 2:
        c1 = c1 + 1
        print("in", w.a.id)
        w.a = C(100 + c1)
    print("mid", w.a.id)
    w.a = C(101)
    print("end", w.a.id, w.b.id)
