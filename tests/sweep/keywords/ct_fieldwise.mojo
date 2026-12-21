@fieldwise_init
struct S:
    var x: Int
    var y: Int


def main():
    var s = S(y=1, x=2)
    print(s.x, s.y)
