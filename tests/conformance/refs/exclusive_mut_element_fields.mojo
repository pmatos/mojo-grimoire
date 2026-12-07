@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int


@fieldwise_init
struct P(Copyable):
    var w: W
    var k: W


def bump(mut w: W, k: W):
    w.n += k.n


def main():
    var xs: List[P] = [P(W(1), W(2))]
    bump(xs[0].w, xs[0].k)
    print(xs[0].w.n)
