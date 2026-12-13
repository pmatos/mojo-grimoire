@fieldwise_init
struct S(Movable):
    var n: Int


def fbl(bs: List[Bool], i: Int):
    pass


def main():
    var b = True
    var s = S(1)
    fbl([b == [1]], s)
