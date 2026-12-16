@fieldwise_init
struct P(Movable):
    var x: Int

    def __deinit__(deinit self):
        print("drop", self.x)


def main():
    var xs: List[P] = [P(1), P(2)]
    xs.__reversed__()
    print(100)
