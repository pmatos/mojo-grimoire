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
    ref r = p^
    print(r.k)
    print(0)
    p.r = Res(5)
    print(p.r.id)
