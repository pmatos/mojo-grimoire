@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop res", self.id)


def pick(x: Res, y: Res) -> Res:
    print("pick", x.id, y.id)
    return Res(x.id + y.id)


@fieldwise_init
struct Outer(Movable):
    var a: Res
    var b: Res

    def __deinit__(deinit self):
        print("deinit start")
        var c = pick(self.b, self.a)
        print("deinit end")


def main():
    var o = Outer(Res(1), Res(2))
    print("made")
