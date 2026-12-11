@fieldwise_init
struct P(Copyable):
    var v: Int


def main():
    var a = P(1)
    var b = P(2)
    ref r = a
    if True:
        ref r = b
        r.v = 9
    r.v = 7
    print(a.v, b.v)
