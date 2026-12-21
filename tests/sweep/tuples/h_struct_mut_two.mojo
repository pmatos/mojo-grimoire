@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: Int
    var b: Int


def two(mut a: Int, mut b: Int):
    a = 8
    b = 9


def main():
    var t = (P(1, 2), P(3, 4))
    two(t[0].a, t[1].a)
    two(t[0].b, t[0].a)
    print(t[0].a, t[0].b, t[1].a)
