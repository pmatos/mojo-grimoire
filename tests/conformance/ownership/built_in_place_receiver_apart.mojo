# #1272: a receiver apart from the destination is moved freely.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct H(Movable):
    var cs: List[Cell]

    def __init__(out self):
        self.cs = [Cell(1)]

    def eat(var self) -> Cell:
        return Cell(len(self.cs) + 1)


def main():
    var h = H()
    var g = H()
    h.cs[0] = g^.eat()
    print(h.cs[0].n)
