@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __getitem__(self, i: Int, i: Int) -> Int:
        return 1


def main():
    var xs = [S(1)]
    print(xs[zz][0])
