@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: Int
    var b: Int


def main():
    var t = (P(1, 2), 3)
    print(t[0].c)
