@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def int(var w: W):
    print("int")
    if 1 > 2:
        print(w.n)


def typed(var w: W):
    print("typed")
    if UInt32(1) > UInt32(2):
        print(w.n)


def shifted(var w: W):
    print("shifted")
    if UInt32(369) >> 12 > UInt32(1):
        print(w.n)


def floating(var w: W):
    print("floating")
    if Float64(1) > 2.5:
        print(w.n)


def pair(var w: W):
    print("pair")
    if (1, 2) == (1, 3):
        print(w.n)


def main():
    int(W(1))
    typed(W(2))
    shifted(W(3))
    floating(W(4))
    pair(W(5))
