@fieldwise_init
struct P(Copyable):
    var a: Int8
    var b: Float64


def main():
    var p = P(200, 1)
    p.a = 300
    p.b = 7 / 2
    print(p.a, p.b)
