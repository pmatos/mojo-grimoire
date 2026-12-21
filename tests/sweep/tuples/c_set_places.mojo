@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: Int
    var b: Int


def main():
    var p = P(1, 2)
    var xs = [1, 2]
    p.b, xs[0] = (8, 9)
    print(p.a, p.b, xs[0], xs[1])
