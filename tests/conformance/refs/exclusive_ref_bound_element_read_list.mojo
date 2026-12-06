@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int


def inspect(ref w: W, xs: List[W]):
    print(w.n + len(xs))


def main():
    var xs: List[W] = [W(1), W(2)]
    ref e = xs[1]
    inspect(e, xs)
