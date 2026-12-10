struct C(ImplicitlyCopyable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

    def __deinit__(deinit self):
        print("drop", self.id)


struct H(Movable):
    var l: List[C]
    var a: C

    def __init__(out self, var l: List[C], var a: C):
        self.l = l^
        self.a = a^


def f(mut h: H, k: Int):
    h.l[0] = C(k)
    print("in", h.a.id)
    h.a = C(k + 1)
    print("mid")


def main():
    var h = H([C(1)], C(2))
    f(h, 10)
    print("out", h.l[0].id)
