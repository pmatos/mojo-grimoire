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


def mkp(x: C) -> P:
    print("mkp", x.id)
    return P(C(x.id + 100), C(x.id + 200))


def main():
    var q = Q(P(C(1), C(2)), C(3))
    print("go", q.p.r.id)
    q.p.r = C(10)
    print("set", q.p.r.id)
    q.p = mkp(q.p.s)
    print("end", q.p.r.id, q.c.id)
