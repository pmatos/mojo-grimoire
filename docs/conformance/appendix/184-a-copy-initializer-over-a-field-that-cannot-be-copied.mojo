@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct S(Copyable):
    var r: Res
    def __init__(out self, *, copy: Self):
        print("copying")
        self.r = Res(copy.r.id)


def main():
    var s = S(Res(1))
    var t = s.copy()
    print(t.r.id)
