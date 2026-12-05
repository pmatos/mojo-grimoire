@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def mk(mut xs: List[R]) -> R:
    xs[0].x += 1
    return R(7)


def main():
    var xs: List[R] = [R(1), R(2)]
    xs[1] = mk(xs)
    print(xs[0].x, xs[1].x)
