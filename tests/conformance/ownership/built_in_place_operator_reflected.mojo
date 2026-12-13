# #1272: a reflected operator takes its right operand as self.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct B(Movable):
    var ws: List[Cell]

    def __init__(out self):
        self.ws = [Cell(1)]

    def __radd__(var self, n: Int) -> Cell:
        return Cell(n)


def main():
    var a = B()
    a.ws[0] = 1 + a^
    print(1)
