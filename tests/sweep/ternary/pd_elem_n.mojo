@fieldwise_init
struct U(Copyable):
    var n: Int


def inc(mut n: Int):
    n += 1


def f(c: Bool):
    var l = [U(1), U(2)]
    inc(l[0].n if c else l[1].n)


def main():
    f(True)
    print("--")
    f(False)
