@fieldwise_init
struct Cell(Movable):
    var n: Int


def build(x: Cell) -> List[Cell]:
    return [Cell(x.n + 3)]


def main():
    var h: def(x: Cell) thin -> List[Cell] = build
    var cs: List[Cell] = [Cell(1)]
    var ds: List[Cell] = [Cell(2)]
    cs = h(ds[0])
    print(cs[0].n, ds[0].n)
