@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    var a = [xs.__iter__()]
    var b = a.copy()
    for v in b[0]: print(v.x)
    print(100)
