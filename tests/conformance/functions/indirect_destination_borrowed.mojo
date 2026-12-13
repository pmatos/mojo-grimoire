# #1272: a transfer to a borrowing parameter moves nothing.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def look(cs: List[Cell]) -> Cell:
    return Cell(len(cs) + 1)


def main():
    var cs: List[Cell] = [Cell(1)]
    var h: def(cs: List[Cell]) thin -> Cell = look
    cs[0] = h(cs^)
    print(cs[0].n)
