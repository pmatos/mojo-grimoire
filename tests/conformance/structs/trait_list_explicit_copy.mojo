@fieldwise_init
struct S(Copyable & Movable):
    var n: Int


def main():
    var x = S(2)
    var y = x.copy()
    print(x.n, y.n)
