# #1272: a source apart from the destination is moved freely.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return cs.pop()


def main():
    var cs: List[Cell] = [Cell(1)]
    var ds: List[Cell] = [Cell(2)]
    var h = take
    cs[0] = h(ds^)
    print(cs[0].n)
