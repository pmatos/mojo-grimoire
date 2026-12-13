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


def f(k: Int):
    var w = W(C(1), C(2))
    var t = w.a^
    print("moved", t.id)
    var i = 0
    while i < 2:
        if i < k:
            w.a = C(5 + i)
            print("set", w.a.id)
        i += 1
    print("mid")
    w.a = C(6)
    print("end", w.a.id, w.b.id)


def main():
    f(1)
    f(0)
