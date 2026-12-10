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


def f(var w: W):
    var i = 0
    while i < 2:
        w.a = C(10 + i)
        print("it", w.a.id)
        i += 1
    print("end")


def main():
    f(W(C(1), C(2)))
