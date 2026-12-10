@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C


def p(c: Bool):
    var w: W
    w.b = C(2)
    if c:
        w.a = C(1)
    else:
        w.a = C(5)
    print("a", w.a.id)
    print("mid")
    w.a = C(3)
    print("end", w.b.id, w.a.id)


def q():
    var w: W
    w.b = C(2)
    w.a = C(1)
    print("a", w.a.id)
    print("mid")
    w.a = C(3)
    print("end", w.b.id, w.a.id)


def main():
    p(True)
    print("--")
    p(False)
    print("--")
    q()
