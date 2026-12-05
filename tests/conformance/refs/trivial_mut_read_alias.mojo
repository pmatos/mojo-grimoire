@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def f(mut r: R, s: R):
    r.x += 10
    print(r.x, s.x)


def main():
    var a = R(1)
    f(a, a)
    print(a.x)
