@fieldwise_init
struct C(ImplicitlyCopyable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct P(Movable):
    var r: C
    var s: C


@fieldwise_init
struct Q(Movable):
    var p: P
    var c: C


def usep(p: P):
    print("usep", p.r.id)


def f(k: Int):
    var q = Q(P(C(1), C(2)), C(3))    # q.p has fields r and s
    print("go", q.p.r.id)
    q.p.r = C(10)
    if k > 0:
        q.p = P(C(20), C(21))
    print("c", q.c.id)
    q.p.r = C(30)
    usep(q.p)


def main():
    f(0)
