@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    var it = xs.__iter__()
    var j = it^
    it = xs.__iter__()
    for v in it:
        print(v.x)
    print(9)
    print(100)
