# #1272: the operand of a unary operator is moved.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct B(Movable):
    var ws: List[Cell]

    def __init__(out self):
        self.ws = [Cell(1)]

    def __neg__(var self) -> Cell:
        return Cell(1)


def main():
    var a = B()
    a.ws[0] = -(a^)
    print(1)
