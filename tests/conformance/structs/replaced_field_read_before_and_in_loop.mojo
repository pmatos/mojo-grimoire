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
    print("before", w.a.id)
    for _ in range(2):
        print("loop", w.a.id)
    w.a = C(3)
    print("end", w.a.id)
