@fieldwise_init
struct Res(Movable):
    var id: Int
    var go: Bool

    def __deinit__(deinit self):
        print("drop", self.id)


def main():
    var i = 0
    while i < 2:
        var b = Res(10 + i, False)
        while b.go:
            b = Res(20, False)
        print("outer", i)
        i += 1
    print("after")
