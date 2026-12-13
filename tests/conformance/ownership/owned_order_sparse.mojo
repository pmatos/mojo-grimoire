@fieldwise_init
struct Cell(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


def use(var x: Cell, var xy: Cell, take: Bool):
    var xx = Cell(3)
    var y = Cell(4)
    if take:
        print(x.n, xx.n, x.n)
    print(y.n, xy.n)


def main():
    use(Cell(1), Cell(2), True)
    use(Cell(5), Cell(6), False)
