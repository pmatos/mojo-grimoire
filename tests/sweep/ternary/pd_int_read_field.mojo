@fieldwise_init
struct P(Copyable):
    var a: Int
    var b: Int


def f(c: Bool, p: P):
    ref r = p.a if c else p.b
    print(r)


def main():
    f(True, P(1, 2))
