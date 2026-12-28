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
    var i = 0
    while i < w.a.id + 1:
        print("loop", i)
        i += 1
    w.a = C(3)
    print("end", w.a.id)
