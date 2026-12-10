@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __setitem__(mut self, i: Int, i: Int):
        pass


def main():
    var s = S(1)
    var t = s[1]
    print(zz)
