# A duplicated name is reported before the place's lack of a memory origin.
@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def show(a: R):
    var c = 1
    ref c = a.x
    print(c)


def main():
    show(R(1))
