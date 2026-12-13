@fieldwise_init
struct Noisy(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("del", self.id)


def main():
    var xs: List[Noisy] = [Noisy(1), Noisy(2)]
    print("len", xs.byte_length())
    print("after")
