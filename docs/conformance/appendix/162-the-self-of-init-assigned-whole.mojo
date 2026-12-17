@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


@fieldwise_init
struct T(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("del", self.id)


struct Mk(Movable):
    var k: Int
    var x: Res
    var y: Res

    def __init__(out self, k: Int, var x: Res, var y: Res):
        var t = T(3)
        if k < 0:
            self.k = k
            self.x = x^
            self.y = y^
            return
        self.k = k
        self.x = Res(8)
        self.y = Res(9)
        self.show()
        print(t.id)
        self = Mk(-1, x^, y^)
        print("assigned")

    def show(self):
        print("show", self.k)

    def __deinit__(deinit self):
        print("mk", self.k)


def main():
    var m = Mk(1, Res(1), Res(2))
    print(m.k)
