# A field of `self` in a `read` method of a `TrivialRegisterPassable` type.
@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int

    def show(self):
        ref c = self.x
        print(c)


def main():
    var r = R(1)
    r.show()
