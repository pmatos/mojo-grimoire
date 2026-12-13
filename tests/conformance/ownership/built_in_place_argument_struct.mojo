# #1272: a struct that holds the destination is moved.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct H(Movable):
    var cs: List[Cell]

    def __init__(out self):
        self.cs = [Cell(1)]


def take(var h: H) -> Cell:
    return Cell(len(h.cs))


def main():
    var h = H()
    h.cs[0] = take(h^)
    print(1)
