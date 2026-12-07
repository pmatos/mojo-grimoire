# `P` is used by location, so a field of a value passed `read` is a place.
@fieldwise_init
struct P(Copyable):
    var y: Int


def show(p: P):
    ref c = p.y
    print(c)


def main():
    show(P(1))
