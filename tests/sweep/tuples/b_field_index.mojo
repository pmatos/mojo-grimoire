@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: Int
    var b: Int


def main():
    var p = P(0, 1)
    var t = (4, 5)
    print(t[p.a])
