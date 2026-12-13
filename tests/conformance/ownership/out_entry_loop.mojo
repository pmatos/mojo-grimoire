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


def fill(mut x: W, flag: Bool, out r: C):
    x.a.n = C(2)
    r = C(7)
    var keep = flag
    while keep:
        keep = False
        r = C(8)


def main():
    var x = W(U(C(1)))
    var r = fill(x, True)
    print(x.a.n.id, r.id)
    x = W(U(C(1)))
    r = fill(x, False)
    print(x.a.n.id, r.id)
