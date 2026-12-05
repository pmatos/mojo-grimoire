@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


@fieldwise_init
struct P(Copyable):
    var r: R
    var y: Int


def f(mut p: P, r: R):
    p.r.x += 10
    print(p.r.x, r.x)


def main():
    var p = P(R(1), 2)
    f(p, p.r)
