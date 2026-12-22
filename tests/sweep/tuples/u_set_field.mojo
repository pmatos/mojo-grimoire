@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: Int
    var b: Int


def main():
    var p = P(1, 2)
    p.a, p.b = (p.b, p.a)
    print(p.a, p.b)
