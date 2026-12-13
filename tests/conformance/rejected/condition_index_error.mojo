@fieldwise_init
struct S(Movable):
    var x: Int


def main():
    var xs: List[S] = [S(2)]
    if xs[False]:
        print(1)
