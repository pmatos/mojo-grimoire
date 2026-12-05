@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def main():
    var a = R(1)
    var xs: List[R] = [a^, a^]
    xs[0].x = 7
    print(xs[0].x, xs[1].x, a.x)
