@fieldwise_init
struct S(Copyable):
    var n: Int


def main():
    var s = S(1)
    var t = S(copy=s)
    print(t.n, s.n)
