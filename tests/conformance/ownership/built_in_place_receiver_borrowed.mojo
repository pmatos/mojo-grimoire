# #1272: a borrowing receiver moves nothing.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct H(Movable):
    var cs: List[Cell]

    def __init__(out self):
        self.cs = [Cell(1)]

    def look(self) -> Cell:
        return Cell(len(self.cs) + 1)


def main():
    var h = H()
    h.cs[0] = h^.look()
    print(h.cs[0].n)
