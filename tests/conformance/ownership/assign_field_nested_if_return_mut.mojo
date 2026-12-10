struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct W(Copyable):
    var a: C
    var b: C

    def __init__(out self, var a: C, var b: C):
        self.a = a^
        self.b = b^


def f(mut w: W, x: Int):
    if x > 0:
        w.a = C(10 + x)
        if x > 1:
            print("in", w.a.id)
            return
        print("one", w.b.id)
    print("end")


def main():
    var w = W(C(1), C(2))
    f(w, 2)
    print("--")
    f(w, 1)
    print("--")
    f(w, 0)
    print("out", w.a.id)
