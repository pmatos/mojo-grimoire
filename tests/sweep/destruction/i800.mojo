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

@fieldwise_init
struct P(Movable):
    var r: C
    var s: C


@fieldwise_init
struct Q(Movable):
    var p: P
    var c: C


def usep(p: P):
    print("usep", p.r.id, p.s.id)


def f(k: Int):
    var q = Q(P(C(1), C(2)), C(3))
    print("go", q.p.r.id)
    q.p.r = C(10)
    print("a")
    if k > 0:
        q.p = P(C(20), C(21))
        print("b", q.p.s.id)
    print("c", q.c.id)
    q.p.r = C(30)
    print("d")
    usep(q.p)
    print("e")


def main():
    f(1)
    print("--")
    f(0)
