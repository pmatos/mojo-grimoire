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
    if c:
        w = W(C(1), C(2))
    else:
        w = W(C(5), C(6))
    print("a", w.a.id)
    print("mid")
    w.a = C(3)
    print("end", w.b.id, w.a.id)


def main():
    p(True)
