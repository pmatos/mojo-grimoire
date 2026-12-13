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


def fill(var x: W, out r: C):
    x.a.n = C(2)
    r = C(x.a.n.id + 4)


def main():
    var x = W(U(C(1)))
    var r = fill(x^)
    print(r.id)
