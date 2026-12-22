@fieldwise_init
struct U(Copyable):
    var n: Int


def inc(mut n: Int):
    n += 1


def f(c: Bool):
    var u = U(1)
    var v = U(2)
    ref r = u
    inc(r.n if c else v.n)


def main():
    f(True)
    print("--")
    f(False)
