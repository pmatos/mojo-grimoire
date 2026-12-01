@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


def look(r: Res):
    _ = r^
    print("look")


def main():
    var a = Res(1)
    look(a)
