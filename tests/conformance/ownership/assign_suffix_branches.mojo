@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C


def run(take: Bool, stop: Bool):
    var w = W(C(10), C(20))
    print("before", w.a.id)
    if take:
        w.a = C(11)
        if stop:
            print("return", w.b.id)
            return
        w.a = C(12)
    else:
        w.a = C(13)
    print("after", w.a.id, w.b.id)


def main():
    run(True, True)
    run(True, False)
    run(False, False)
