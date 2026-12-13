@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var l: List[Res] = [Res(1)]
    ref r = l[zz]^
    print(r.id)
