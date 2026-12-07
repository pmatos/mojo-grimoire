# The field of a `TrivialRegisterPassable` value passed `read` is a copy too.
@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def show(a: R):
    ref c = a.x
    print(c)


def main():
    show(R(1))
