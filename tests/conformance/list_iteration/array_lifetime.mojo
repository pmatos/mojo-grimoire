@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    var a = [xs.__iter__()]
    print(8)
    for v in a[0]: print(v.x)
    print(9)
    print(100)
