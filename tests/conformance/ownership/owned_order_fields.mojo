@fieldwise_init
struct Cell(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


@fieldwise_init
struct Pair(Movable):
    var left: Cell
    var right: Cell

    def show(deinit self):
        print(self.right.n, self.left.n, self.right.n)


def main():
    var p = Pair(Cell(3), Cell(4))
    p^.show()
    print("done")
