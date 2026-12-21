@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: Int
    var b: Int


def main():
    var t = (P(1, 2), 2)
    print(t)
