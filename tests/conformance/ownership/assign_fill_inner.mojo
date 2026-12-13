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


@fieldwise_init
struct H(Movable):
    var inner: W


def f(k: Int):
    var w = H(W(C(1), C(2)))
    var t = w.inner.a^
    print("moved", t.id)
    if k > 0:
        w.inner.a = C(5)
        print("set", w.inner.a.id)
    print("mid")
    w.inner.a = C(6)
    print("end", w.inner.a.id, w.inner.b.id)


def main():
    f(1)
    f(0)
