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
    while i < 5:
        print("it", w.a.id)
        w.a = C(10 + i)
        if i == 2:
            break
        i += 1
    print("end", w.a.id)


def main():
    f(W(C(1), C(2)))
