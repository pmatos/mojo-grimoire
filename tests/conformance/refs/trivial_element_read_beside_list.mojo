@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def f(mut xs: List[R], r: R):
    xs[0].x += 10
    print(xs[0].x, r.x)


def main():
    var xs: List[R] = [R(1)]
    f(xs, xs[0])
