@fieldwise_init
struct T(Movable):
    var v: Int

    def __deinit__(deinit self):
        print("drop", self.v)


def pz(x: T) -> Int:
    print("pz", x.v)
    return x.v


struct S2(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, i: Int) -> Int:
        print("get", i)
        return i + 7

    def __setitem__(mut self, i: Int, v: Int):
        print("set", i)


def main():
    var s = S2()
    var a = T(1)
    print(s[pz(a)])
    print("end")
