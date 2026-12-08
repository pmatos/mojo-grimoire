# The lack of a memory origin is a type-tier error, before a use of an
# uninitialized local.
@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def show(a: R):
    var y: Int
    ref c = a
    print(c.x, y)


def main():
    show(R(1))
