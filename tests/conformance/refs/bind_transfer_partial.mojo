@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct Pair(Movable):
    var r: Res
    var k: Int


def main():
    var p = Pair(Res(4), 7)
    var q = p.r^
    ref r = p^
    print(r.k)
