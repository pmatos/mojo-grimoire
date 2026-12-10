@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


def pz(x: T) -> Int:
    print("pz", x.v)
    return x.v


struct W(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("wdrop", self.n)


def main():
    var ws: List[W] = [W(0), W(1), W(2)]
    var a = T(1)
    print(ws[pz(a)].n)
    print("end")
