@fieldwise_init
struct P(TrivialRegisterPassable):
    var n: Int


def sr(ref a: P) -> ref [a] P:
    return a


def main():
    var x = P(7)
    ref r = sr(x)
    print(r.n)
