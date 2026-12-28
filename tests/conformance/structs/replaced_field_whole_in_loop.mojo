@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C


def show(c: C):
    print("loop", c.id)


def main():
    var w = W(C(1), C(2))
    for _ in range(2):
        show(w.a)
    w.a = C(3)
    print("end", w.a.id)
