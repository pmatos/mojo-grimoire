@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    for _ in xs^: print(4)
    print(100)
