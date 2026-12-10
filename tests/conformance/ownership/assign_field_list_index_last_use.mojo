struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("tdrop", self.v)


struct H(Movable):
    var l: List[C]
    var a: C

    def __init__(out self, var l: List[C], var a: C):
        self.l = l^
        self.a = a^


def pz(x: T) -> Int:
    print("pz", x.v)
    return x.v


def main():
    var h = H([C(1), C(2)], C(3))
    var t = T(1)
    h.l[pz(t)] = C(8)
    print("b", h.l[1].id)
    h.a = C(7)
    print("c", h.a.id)
