@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int


def inspect(ref w: W, ref xs: List[W]):
    print(w.n + len(xs))


def main():
    var xs: List[W] = [W(1), W(2)]
    inspect(xs[0], xs)
