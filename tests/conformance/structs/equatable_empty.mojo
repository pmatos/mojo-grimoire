@fieldwise_init
struct P(Equatable, Movable):
    pass


def main():
    var a = P()
    print(a == a, a != a)
