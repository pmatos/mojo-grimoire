# #1272: a named result is built in the destination.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def mk(var cs: List[Cell], out r: Cell):
    r = Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    cs[0] = mk(cs^)
    print(1)
