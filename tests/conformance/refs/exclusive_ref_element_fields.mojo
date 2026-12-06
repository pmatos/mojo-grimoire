@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int


@fieldwise_init
struct P(Copyable):
    var w: W
    var k: W


def inspect(ref w: W, k: W):
    print(w.n + k.n)


def main():
    var xs: List[P] = [P(W(1), W(2)), P(W(3), W(4))]
    var a: Array[P, 2] = [P(W(5), W(6)), P(W(7), W(8))]
    inspect(xs[0].w, xs[1].k)
    inspect(a[1].w, a[0].k)
