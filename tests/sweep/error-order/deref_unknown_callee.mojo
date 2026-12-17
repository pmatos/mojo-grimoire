@fieldwise_init
struct P(Copyable):
    var a: Int


def main():
    var p = P(1)
    print(nope(p).a)
