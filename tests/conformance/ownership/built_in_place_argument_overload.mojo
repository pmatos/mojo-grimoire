# #1272: an overloaded call moves the source.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def take(n: Int) -> Cell:
    return Cell(n)


def main():
    var cs: List[Cell] = [Cell(1)]
    cs[0] = take(cs^)
    print(1)
