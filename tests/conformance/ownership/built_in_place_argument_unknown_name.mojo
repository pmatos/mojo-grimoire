# #1272: typing errors precede the conflict.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell], n: Int) -> Cell:
    return Cell(n)


def main():
    var cs: List[Cell] = [Cell(1)]
    cs[0] = take(cs^, missing)
    print(1)
