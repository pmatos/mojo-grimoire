@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __getitem__(self, i: Int) -> ref [i] Int:
        return i

    def __setitem__(mut self, i: Int, v: Int):
        pass


def main():
    var s = S(1)
    s[1] = 1
    print(zz)
