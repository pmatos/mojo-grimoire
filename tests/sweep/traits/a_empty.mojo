trait K:
    pass


@fieldwise_init
struct S(K):
    var n: Int


def main():
    var t0 = S(1)
    print(t0.n)
