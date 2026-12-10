@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __iadd__(mut self, o: Nope):
        pass


def main():
    var s = S(1)
    s += 1
    print(zz)
