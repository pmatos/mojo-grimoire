@fieldwise_init
struct P(ImplicitlyCopyable):
    var a: Int


def main():
    var p = P(1)
    var f = False
    print(f == [p, []])
