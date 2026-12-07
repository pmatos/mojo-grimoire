# Typing the place is reported before its lack of a memory origin.
@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def show(a: R):
    ref c = a.nope
    print(c)


def main():
    show(R(1))
