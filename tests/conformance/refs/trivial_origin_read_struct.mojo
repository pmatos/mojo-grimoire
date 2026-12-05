@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def same(a: R) -> ref[a] R:
    return a


def main():
    var r = R(1)
    ref c = same(r)
    print(c.x)
