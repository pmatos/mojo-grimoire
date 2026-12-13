@fieldwise_init
struct Cell(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("drop", self.n)


def borrow(ref cell: Cell) -> ref [cell] Cell:
    return cell


def index(a: Cell, b: Cell) -> Int:
    print("index", a.n, b.n)
    return a.n + b.n


def main():
    var xs: List[Int] = [10, 11, 12]
    var offset = Cell(1)
    xs[index(borrow(Cell(0)), offset)] = 21
    print(xs[1])
