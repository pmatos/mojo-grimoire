@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct U(Movable):
    var n: C


@fieldwise_init
struct W(Movable):
    var a: U

    def fill(deinit self, out r: C):
        self.a.n = C(5)
        print(self.a.n.id)
        r = C(6)


def main():
    var x = W(U(C(4)))
    var r = x^.fill()
    print(r.id)
