# #1272: a field receiver holds the destination.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct H(Movable):
    var cs: List[Cell]

    def __init__(out self):
        self.cs = [Cell(1)]

    def eat(var self) -> Cell:
        return Cell(len(self.cs))


struct W(Movable):
    var a: H

    def __init__(out self):
        self.a = H()


def main():
    var w = W()
    w.a.cs[0] = w.a^.eat()
    print(1)
