# #1272: the destination is reached through a reference.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    ref r = cs[0]
    r = take(cs^)
    print(1)
