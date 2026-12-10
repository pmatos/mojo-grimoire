@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __iadd__(mut self, o: Int, o: Int):
        pass


def main():
    var s = S(1)
    s += zz
