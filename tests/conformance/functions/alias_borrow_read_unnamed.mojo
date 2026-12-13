@fieldwise_init
struct Cell(Movable):
    var n: Int


def build(x: Cell) -> List[Cell]:
    return [Cell(x.n + 3)]


def main():
    var h: def(Cell) thin -> List[Cell] = build
    var cs: List[Cell] = [Cell(1)]
    cs = h(cs[0])
    print(cs[0].n)
