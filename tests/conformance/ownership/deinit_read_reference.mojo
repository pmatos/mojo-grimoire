@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop res", self.id)


@fieldwise_init
struct Inner(Movable):
    var r: Res


def pick(x: Res, y: Res) -> Res:
    print("pick", x.id, y.id)
    return Res(x.id + y.id)


@fieldwise_init
struct Outer(Movable):
    var a: Res
    var b: Inner

    def __deinit__(deinit self):
        print("deinit start")
        ref r = self
        var c = pick(r.b.r, r.a)
        print("deinit end")


def main():
    var o = Outer(Res(1), Inner(Res(2)))
    print("made")
