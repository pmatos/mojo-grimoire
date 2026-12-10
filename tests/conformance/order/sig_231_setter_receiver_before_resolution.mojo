@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __getitem__(self, i: Int) -> Int:
        return 1

    def __setitem__(mut self, i: Int, v: Int, v: Int):
        pass


def main():
    var xs = [S(1)]
    xs[zz][0] = 1
