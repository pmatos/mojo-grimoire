@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


@fieldwise_init
struct P(Copyable):
    var r: R
    var y: Int


def main():
    var p = P(R(1), 2)
    var b = p.r^
    print(b.x, p.r.x)
