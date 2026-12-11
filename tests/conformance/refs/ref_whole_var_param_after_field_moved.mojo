struct C(ImplicitlyCopyable):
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

    def __deinit__(deinit self):
        print("wdrop")

    def get(deinit self):
        take(self.b^)
        ref r = self
        print("x", r.a.id)


def take(var c: C):
    print("take", c.id)


def f(var w: W):
    take(w.b^)
    ref r = w
    print("fx", r.a.id)
    w.b = C(5)


def main():
    f(W(C(11), C(12)))
    var w = W(C(1), C(2))
    w^.get()
