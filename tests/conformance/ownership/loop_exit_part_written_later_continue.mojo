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
    var i = 0
    while i < 3:
        i += 1
        w.a = C(10 + i)
        if i == 2:
            continue
        w.a = C(20 + i)
    print("end", w.b.id)
