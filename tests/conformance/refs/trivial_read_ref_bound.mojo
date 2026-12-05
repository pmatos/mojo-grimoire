@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def inspect(a: R, ref b: R):
    print(a.x + b.x)


def main():
    var r = R(1)
    ref e = r
    inspect(r, e)
    inspect(e, r)
    inspect(e, e)
