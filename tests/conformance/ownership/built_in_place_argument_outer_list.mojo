# #1272: an outer list of the destination is moved.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct H(Movable):
    var cs: List[Cell]

    def __init__(out self):
        self.cs = [Cell(1)]


def take(var hs: List[H]) -> Cell:
    return Cell(len(hs))


def main():
    var hs: List[H] = [H()]
    hs[0].cs[0] = take(hs^)
    print(1)
