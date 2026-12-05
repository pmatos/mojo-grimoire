@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def inspect(ref a: R, b: R):
    print(a.x + b.x)


def main():
    var r = R(1)
    inspect(r, r)
