struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


def pick(x: C, y: C) -> C:
    print("pick", x.id, y.id)
    return C(x.id + y.id)

struct W(Movable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^

    def __deinit__(deinit self):
        print("wdrop")

    def consume(deinit self, k: Int):
        if k > 0:
            self.a = C(9)
        print("y", self.a.id)
        self.b = C(8)


def main():
    var w = W(C(1), C(2))
    w^.consume(1)
    var u = W(C(3), C(4))
    u^.consume(0)
    print("end")
