@fieldwise_init
struct S(Copyable, Movable):
    var x: Int


def main():
    var xs: List[S] = [S(1)]
    var y = xs.unsafe_get(1 - 1)
    print(y.x)
