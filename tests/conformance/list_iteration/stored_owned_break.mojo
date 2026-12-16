@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    var it = xs^.__iter__()
    print(8)
    for x in it^:
        print(x.x)
        break
    print(100)
