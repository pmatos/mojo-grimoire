# #1272: an earlier argument reads the moved source.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell], n: Int) -> Cell:
    return Cell(n)


def main():
    var cs: List[Cell] = [Cell(1)]
    cs[0] = take(cs^, len(cs))
    print(1)
