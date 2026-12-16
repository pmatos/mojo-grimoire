@fieldwise_init
struct M(Movable, Copyable):
    var i: Int

    def __deinit__(deinit self):
        print(self.i)


def main():
    var xs: List[M] = [M(1)]
    xs.clear()
    xs^._unsafe_assume_destroyed_and_deallocate()
