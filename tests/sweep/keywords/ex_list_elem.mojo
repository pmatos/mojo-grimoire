@fieldwise_init
struct P(Copyable):
    var x: Int
    var y: Int


def main():
    var ps = [P(y=1, x=2), P(1, y=3)]
    print(ps[0].x, ps[1].y)
