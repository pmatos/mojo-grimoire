struct C(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct W(Movable):
    var a: C
    var k: Int

    def __init__(out self, var a: C, k: Int):
        self.a = a^
        self.k = k


def f(var w: W):
    print("go", w.a.id)
    w.a
    print("mid")
    w.a = C(10)
    print("after", w.a.id)


def g(var w: W):
    print("go", w.a.id)
    w.a^
    print("mid")
    w.a = C(20)
    print("after", w.a.id)


def main():
    f(W(C(1), 0))
    print("--")
    g(W(C(2), 0))
