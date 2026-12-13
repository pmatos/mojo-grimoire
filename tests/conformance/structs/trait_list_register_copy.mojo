@fieldwise_init
struct S(Movable & TrivialRegisterPassable):
    var n: Int


def main():
    var x = S(2)
    var y = x^
    print(x.n, y.n)
