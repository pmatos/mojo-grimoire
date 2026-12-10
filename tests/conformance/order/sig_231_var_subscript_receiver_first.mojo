@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __getitem__(self, i: Int, i: Int) -> Int:
        return 1

    def __setitem__(mut self, i: Int, v: Int):
        pass


def main():
    var xs = [S(1)]
    var y = xs[zz][0]
    print(y)
