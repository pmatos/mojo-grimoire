@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var p: Res = Res(4)
    var y = p^
    ref r = p^
    p = Res(4)
    print(r.id)
