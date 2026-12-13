# #1272: the moved argument holds the call's destination.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    var h: def(var cs: List[Cell]) thin -> Cell = take
    cs[0] = h(cs^)
    print(1)
