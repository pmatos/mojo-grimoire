@fieldwise_init
struct S(Movable):
    var n: Int


def rd(mut s: S) -> Int:
    return s.n


def main():
    var a = S(3)
    print(rd(a^))
    print(a.n)
