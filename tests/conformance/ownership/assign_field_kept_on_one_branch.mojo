@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C


def f(k: Int):
    var w = W(C(1), C(2))
    print("go", w.a.id)
    if k > 0:
        var t = w.a^
        print("moved", t.id)
    else:
        print("kept")
    w.a = C(10)
    print("end", w.a.id, w.b.id)


def main():
    f(0)
