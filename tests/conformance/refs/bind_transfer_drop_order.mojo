@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct Pair(Movable):
    var a: Res
    var b: Res

    def __deinit__(deinit self):
        ref r = self^
        print(r.b.id, r.a.id)


def main():
    var a = Pair(Res(1), Res(2))
    print(99)
