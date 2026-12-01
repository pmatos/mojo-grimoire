@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def touch(mut r: Res):
    _ = r^
    print("touched", r.id)


def main():
    var a = Res(1)
    _ = a^
    print("still", a.id)
    touch(a)
    var b = Res(2)
    _ = b^
    print("end")
