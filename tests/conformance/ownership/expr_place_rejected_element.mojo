@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var xs: List[Res] = [Res(1)]
    var ys = xs^
    xs[0]
    print(len(ys))
