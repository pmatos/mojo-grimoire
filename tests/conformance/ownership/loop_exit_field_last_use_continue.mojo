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
    while i < 3:
        i += 1
        var c = C(20 + i)
        if i == 2:
            continue
        w.b = c
        print("set", w.b.id)
    print("end", w.b.id)


def main():
    f(W(C(1), C(2)))
