@fieldwise_init
struct Res(Movable):
    var id: Int
    var go: Bool

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var a = Res(1, True)    # Res prints its id when destroyed
    var i = 0
    while a.go:
        a = Res(10 + i, i < 1)
        i += 1
    print("after", i)
