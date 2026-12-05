@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def g(mut r: R) -> Int:
    r.x += 10
    return 0


def f(s: R, t: Int):
    print(s.x, t)


def main():
    var a = R(1)
    f(a, g(a))
