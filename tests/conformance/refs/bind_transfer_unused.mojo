@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var p = Res(4)
    print("before")
    ref r = p^
    print("after")
