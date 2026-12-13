@fieldwise_init
struct S(Movable):
    var n: Int


def fba(b: Bool, i: Int):
    pass


def main():
    var b = True
    var s = S(1)
    fba(b == [1], s)
