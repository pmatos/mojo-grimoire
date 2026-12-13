# #1272: only the outermost call builds in the destination.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def wrap(var c: Cell) -> Cell:
    return c^


def main():
    var cs: List[Cell] = [Cell(1)]
    cs[0] = wrap(take(cs^))
    print(1)
