# `self` of a `read` method of a `TrivialRegisterPassable` type is a copy.
@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int

    def show(self):
        ref c = self
        print(c.x)


def main():
    var r = R(1)
    r.show()
