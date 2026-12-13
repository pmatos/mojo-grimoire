@fieldwise_init
struct Cell(Movable):
    var n: Int


def grow(cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def main():
    var h: def(mut other: List[Cell]) thin -> Cell = grow
    var cs: List[Cell] = [Cell(1)]
    cs[0] = h(cs)
    print(cs[0].n)
