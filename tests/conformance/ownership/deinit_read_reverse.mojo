@fieldwise_init
struct Res(Movable):
    var id: Int

    def __add__(self, other: Res) -> Res:
        print("pick", self.id, other.id)
        return Res(self.id + other.id)

    def __deinit__(deinit self):
        print("drop res", self.id)


@fieldwise_init
struct Inner(Movable):
    var r: Res


@fieldwise_init
struct Outer(Movable):
    var b: Inner
    var a: Res

    def __deinit__(deinit self):
        print("deinit start")
        self.b.r = self.a + self.b.r
        print("deinit end")


def main():
    var o = Outer(Inner(Res(2)), Res(1))
    print("made")
