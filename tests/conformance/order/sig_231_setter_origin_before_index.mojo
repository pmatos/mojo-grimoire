@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __getitem__(self, i: Int) -> Int:
        return 1

    def __setitem__(mut self, i: Int, v: Int) -> ref [i] Int:
        return i


def main():
    var s = S(1)
    s[zz] = 1
