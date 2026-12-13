@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var p = Res(4)
    ref r = p^
    var u = p^
    print(r.id)
