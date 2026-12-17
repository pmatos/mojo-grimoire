@fieldwise_init
struct K(Copyable):
    var v: Int


struct S(K):
    var x: Int


def main():
    print(1)
