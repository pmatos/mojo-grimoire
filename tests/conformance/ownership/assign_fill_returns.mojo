struct C(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct Mk(Movable):
    var a: C
    var b: C

    def __init__(out self, k: Int, var x: C, var y: C):
        if k < 0:
            self.a = x^
            self.b = y^
            if k < -1:
                return
            else:
                return
            self.a = C(9)
            self.b = C(8)
        if k == 0:
            self.a = C(1)
            self.b = C(2)
        self = Mk(-1, x^, y^)


def main():
    var m = Mk(0, C(3), C(4))
    print(m.a.id)
