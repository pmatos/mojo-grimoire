struct C(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("drop", self.v)


def direct_case():
    var y0 = C(0)
    var y1 = C(1)
    var y2 = C(2)
    print(y0.v)
    print(y1.v)
    print(y2.v)


def ref_case():
    var y0 = C(0)
    var y1 = C(1)
    var y2 = C(2)
    ref r0 = y0
    print(r0.v)
    ref r1 = y1
    print(r1.v)
    ref r2 = y2
    print(r2.v)


def main():
    direct_case()
    ref_case()
