@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    var a = [xs.__iter__(), xs.__iter__()]
    for v in a[1]: print(v.x)
    print(100)
