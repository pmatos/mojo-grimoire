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


def f(var w: W, x: Int):
    w.a = C(10)
    if x > 0:
        if x > 1:
            print("deep", w.a.id)
        else:
            w.b = C(20)
    print("end")


def main():
    f(W(C(1), C(2)), 2)
    print("--")
    f(W(C(3), C(4)), 1)
    print("--")
    f(W(C(5), C(6)), 0)
