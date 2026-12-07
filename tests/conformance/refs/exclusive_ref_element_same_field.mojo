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
    var a: Array[P, 2] = [P(W(5), W(6)), P(W(7), W(8))]
    inspect(a[0].w, a[1].w)
