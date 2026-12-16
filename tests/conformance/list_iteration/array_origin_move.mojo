@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    var a = [xs.__iter__()]
    var it = a[0]
    var ys = xs^
    for v in it: print(v.x)
    print(100)
