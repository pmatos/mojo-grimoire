# #1272: the conflict precedes a later type error.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    cs[0] = take(cs^)
    var y: Int = Cell(1)
    print(y)
