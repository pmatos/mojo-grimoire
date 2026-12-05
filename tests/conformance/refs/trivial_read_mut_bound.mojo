@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def f(s: R, mut r: R):
    r.x += 10
    print(r.x, s.x)


def main():
    var a = R(1)
    ref e = a
    f(e, a)
    f(a, e)
    print(a.x)
