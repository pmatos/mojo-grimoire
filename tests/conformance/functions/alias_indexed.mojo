@fieldwise_init
struct Cell(Movable):
    var n: Int


def grow(mut cs: List[Cell]) -> Cell:
    cs.append(Cell(0))
    return Cell(len(cs))


def main():
    var hs = [grow]
    var cs: List[Cell] = [Cell(1)]
    cs[0] = hs[0](cs)
    print(cs[0].n)
