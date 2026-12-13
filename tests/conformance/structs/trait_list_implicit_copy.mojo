@fieldwise_init
struct S(Movable & ImplicitlyCopyable):
    var n: Int


def main():
    var x = S(2)
    var y = x
    print(x.n, y.n)
