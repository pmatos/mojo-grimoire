@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)

    def __bool__(self) -> Bool:
        return self.id > 0


def main():
    var a = Res(1)
    var b = Res(2)
    _ = a and b
    print("end")
