@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    var it = xs.__iter__()
    print(6)
    for x in it: print(x.x)
    print(xs[0].x)
    print(100)
