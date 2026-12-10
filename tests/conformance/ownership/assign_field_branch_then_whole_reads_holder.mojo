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


def peek(w: W) -> Int:
    return w.b.id


def cons(var w: W):
    print("cons", w.a.id, w.b.id)

def mk(x: C) -> W:
    print("mk", x.id)
    return W(C(x.id + 100), C(x.id + 200))


def f(k: Int):
    var w = W(C(1), C(2))
    print("go", w.a.id)
    if k > 0:
        w.a = C(10)
        print("set")
    print("mid")
    w = mk(w.b)
    print("end", w.a.id)


def main():
    f(1)
    print("--")
    f(0)
