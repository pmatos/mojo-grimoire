# #1272: a var receiver holds the destination.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct H(Movable):
    var cs: List[Cell]

    def __init__(out self):
        self.cs = [Cell(1)]

    def eat(var self) -> Cell:
        return Cell(len(self.cs))


def main():
    var h = H()
    h.cs[0] = h^.eat()
    print(1)
