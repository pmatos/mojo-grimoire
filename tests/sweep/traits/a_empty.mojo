trait K:
    pass


@fieldwise_init
struct S(K):
    var n: Int


def main():
    print(S(1).n)
