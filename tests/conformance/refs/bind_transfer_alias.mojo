@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var p: Res = Res(4)
    ref q = p
    ref r = q^
    print(r.id)
