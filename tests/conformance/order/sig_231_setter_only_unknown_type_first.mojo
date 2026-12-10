@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __setitem__(mut self, i: Nope, v: Int):
        pass


def main():
    var s = S(1)
    s[1] = 1
    print(zz)
