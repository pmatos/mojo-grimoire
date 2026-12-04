@fieldwise_init
struct W(ImplicitlyCopyable):
    var n: Int


def bump(mut w: W, xs: List[W]):
    w.n += len(xs)


def main():
    var xs: List[W] = [W(1), W(2)]
    bump(xs[0], xs)
    print(xs[0].n)
