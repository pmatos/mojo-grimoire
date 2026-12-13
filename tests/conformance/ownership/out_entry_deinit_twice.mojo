@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct W(Movable):
    var a: C

    def fill(deinit self, out r: C):
        r = C(4)
        r = C(3)


def main():
    var x = W(C(1))
    var r = x^.fill()
    print(r.id)
