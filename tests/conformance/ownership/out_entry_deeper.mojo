@fieldwise_init
struct C(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct U(Movable):
    var n: C


@fieldwise_init
struct V(Movable):
    var v: U


@fieldwise_init
struct W(Movable):
    var a: V


def fill(mut x: W, out r: C):
    x.a.v.n = C(2)
    r = C(3)


def main():
    var x = W(V(U(C(1))))
    var r = fill(x)
    print(x.a.v.n.id, r.id)
