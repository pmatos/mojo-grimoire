def never_taken() -> Bool:
    return False


@fieldwise_init
struct P(Copyable, Movable):
    var x: Int


def mk() -> P:
    return P(4)


def main():
    var n = 0
    while n < 1:
        if never_taken(): continue
        var P = 5
        var q: P = mk()
        print(q.x, P)
        n += 1
