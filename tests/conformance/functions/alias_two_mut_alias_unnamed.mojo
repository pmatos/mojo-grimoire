@fieldwise_init
struct Cell(Movable):
    var n: Int


def grow(mut cs: List[Cell], mut ys: List[Cell]) -> Cell:
    cs.append(Cell(0))
    return Cell(len(ys))


def main():
    var h: def(mut List[Cell], mut List[Cell]) thin -> Cell = grow
    var cs: List[Cell] = [Cell(1)]
    var v = h(cs, cs)
    print(v.n, len(cs))
