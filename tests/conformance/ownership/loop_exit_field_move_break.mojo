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


def take(var c: C):
    print("took", c.id)


def f(var w: W):
    var i = 0
    while i < 3:
        if i == 1:
            take(w.a^)
            w.a = C(50)
            break
        print("it", i)
        i += 1
    print("end", w.a.id, w.b.id)


def main():
    f(W(C(1), C(2)))
