@fieldwise_init
struct Cell(Movable):
    var n: Int


def grow(mut cs: List[Cell], ys: List[Cell]) -> Cell:
    cs.append(Cell(0))
    return Cell(len(ys))


def main():
    var h = grow
    var cs: List[Cell] = [Cell(1)]
    var v = h(cs, cs)
    print(v.n, len(cs))
