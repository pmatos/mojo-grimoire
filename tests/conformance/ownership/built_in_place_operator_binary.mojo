# #1272: the left operand of an operator is moved.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct B(Movable):
    var ws: List[Cell]

    def __init__(out self):
        self.ws = [Cell(1)]

    def __add__(var self, n: Int) -> Cell:
        return Cell(n)


def main():
    var a = B()
    a.ws[0] = (a^) + 1
    print(1)
