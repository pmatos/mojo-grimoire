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


def pick(ref x: C, ref y: C) -> ref [x] C:
    return x


def f(var w: W):
    print("go", w.a.id)
    w.a = C(10)
    print("mid")
    var z = pick(w.b, w.a)
    print("z", z.id)


def g(var w: W):
    print("go", w.a.id)
    w.a = C(30)
    print("mid")
    var z = C(0)
    z = pick(w.b, w.a)
    print("z", z.id)


def main():
    f(W(C(1), C(2)))
    print("--")
    g(W(C(21), C(22)))
