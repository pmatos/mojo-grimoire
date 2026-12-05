@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int


@fieldwise_init
struct P(Copyable):
    var w: W
    var k: W


def inspect(ref w: W, p: P):
    print(w.n + p.k.n)


def main():
    var xs: List[P] = [P(W(1), W(2))]
    inspect(xs[0].w, xs[0])
