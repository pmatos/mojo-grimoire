# A field reached through another field of a value passed `read`.
@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


@fieldwise_init
struct Q(TrivialRegisterPassable):
    var r: R


def show(a: Q):
    ref c = a.r.x
    print(c)


def main():
    show(Q(R(1)))
