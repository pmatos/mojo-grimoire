@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __setitem__(mut self, i: Int, v: Nope):
        pass


def main():
    var s = S(1)
    s[zz] = 1
