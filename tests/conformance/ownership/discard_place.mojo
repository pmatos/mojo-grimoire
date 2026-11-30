@fieldwise_init
struct Res(Movable):
    var id: Int

    def __deinit__(deinit self):
        print("drop", self.id)


struct Pair(Movable):
    var left: Res
    var right: Res

    def __init__(out self, id: Int):
        self.left = Res(id)
        self.right = Res(id + 1)


def main():
    var a = Res(1)
    _ = a
    print("kept", a.id)
    var p = Pair(5)
    _ = p.left
    print("pair", p.right.id)
    var c = Res(9)
    _ = c
    print("end")
