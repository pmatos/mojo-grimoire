# #1272: a list field that holds the destination is moved.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct H(Movable):
    var cs: List[Cell]

    def __init__(out self):
        self.cs = [Cell(1)]


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def main():
    var h = H()
    h.cs[0] = take(h.cs^)
    print(1)
