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
struct W(Movable):
    var b: C

    def __init__(out self, var b: C):
        self.b = b^

    def __deinit__(deinit self):
        var t = In(C(4), C(5))
        t.x = C(6)
        print("t", t.x.id)


def main():
    var w = W(C(3))
    print("end")
