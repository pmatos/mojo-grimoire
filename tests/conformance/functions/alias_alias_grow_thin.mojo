@fieldwise_init
struct Cell(Movable):
    var n: Int


def grow(mut cs: List[Cell]) -> Cell:
    cs.append(Cell(0))
    return Cell(len(cs))


def main():
    var h: def(mut cs: List[Cell]) thin -> Cell = grow
    var cs: List[Cell] = [Cell(1)]
    ref q = cs
    q[0] = h(cs)
    print(cs[0].n)
