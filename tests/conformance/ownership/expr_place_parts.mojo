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
    var p = Pair(3)
    p.left
    p^.right
    var xs: List[Res] = [Res(5)]
    xs[0]
    var arr: Array[Res, 1] = [Res(7)]
    arr[0]
    print("end")
