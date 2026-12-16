@fieldwise_init
struct M(Movable, Copyable):
    var i: Int

    def __deinit__(deinit self):
        print(self.i)


def main():
    var xs: List[M] = [M(1)]
    xs._unchecked_grow(3, M(2))
    print(len(xs))
