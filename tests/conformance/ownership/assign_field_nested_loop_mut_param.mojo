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


def f(mut w: W):
    var i = 0
    while i < 2:
        var j = 0
        while j < 2:
            print("see", w.a.id)
            w.a = C(90 + i * 2 + j)
            j += 1
        i += 1
    print("f end")


def main():
    var w = W(C(1), C(2))
    f(w)
    print("end", w.a.id)
