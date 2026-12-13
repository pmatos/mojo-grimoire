# #1272: an owned receiver without a transfer is copied.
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
    h.cs[0] = h.eat()
    print(1)
