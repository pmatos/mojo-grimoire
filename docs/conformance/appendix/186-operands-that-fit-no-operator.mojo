@fieldwise_init
struct S(Movable):
    var n: Int


def main():
    var x = 1
    var s = S(1)        # S is a Movable struct with no methods
    print(x + s)
