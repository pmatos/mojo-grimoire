@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def both(mut a: R, mut b: R):
    print(a.x + b.x)


def main():
    var r = R(1)
    both(r, r)
