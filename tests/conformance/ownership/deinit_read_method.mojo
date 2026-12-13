@fieldwise_init
struct Res(Movable):
    var id: Int

    def combine(self, other: Res) -> Res:
        print("pick", self.id, other.id)
        return Res(self.id + other.id)

    def __deinit__(deinit self):
        print("drop res", self.id)


@fieldwise_init
struct Inner(Movable):
    var r: Res


@fieldwise_init
struct Outer(Movable):
    var a: Res
    var b: Inner

    def __deinit__(deinit self):
        print("deinit start")
        self.b.r = self.b.r.combine(self.a)
        print("deinit end")


def main():
    var o = Outer(Res(1), Inner(Res(2)))
    print("made")
