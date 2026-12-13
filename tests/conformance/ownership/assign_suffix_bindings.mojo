@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C
    var b: C


def run(take: Bool):
    var w = W(C(10), C(20))
    ref left = w.a
    left = C(11)
    ref right = w.b
    if take:
        left = C(12)
        right = C(21)
    else:
        left = C(13)
    print("after", left.id, right.id)


def main():
    run(True)
    run(False)
