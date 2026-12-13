@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var l: List[Res] = [Res(1)]
    var m = l^
    ref r = l[0]^
    print(r.id)
