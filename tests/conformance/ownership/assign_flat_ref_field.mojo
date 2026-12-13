@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C


def main():
    var w = W(C(1), C(2))
    ref r = w
    r.a = C(3)
    ref s = w.b
    s = C(4)
    print("end", w.a.id, w.b.id)
