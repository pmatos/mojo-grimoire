@fieldwise_init
struct Res(Movable):
    var id: Int
    var go: Bool

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var i = 0
    if i < 1:
        var b = Res(10, False)
        while b.go:
            b = Res(20, False)
        print("then")
    print("after")
