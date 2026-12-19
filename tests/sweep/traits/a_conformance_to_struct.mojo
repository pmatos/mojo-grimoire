struct Q:
    var n: Int


@fieldwise_init
struct S(Q):
    var n: Int


def main():
    print(1)
