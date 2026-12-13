@fieldwise_init
struct Cell(Copyable, Movable):
    var i: Int


def main():
    var xs: List[Cell] = [Cell(1), Cell(0)]
    print(xs[xs[0].i.copy()].i.copy())
