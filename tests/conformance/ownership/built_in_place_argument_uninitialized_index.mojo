# #1272: the destination's index need not be initialized.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    var i: Int
    cs[i] = take(cs^)
    print(1)
