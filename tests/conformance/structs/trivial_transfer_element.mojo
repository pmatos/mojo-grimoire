@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def main():
    var xs: List[R] = [R(1), R(2)]
    var b = xs[0]^
    b.x = 5
    print(b.x, xs[0].x)
