# #1272: the right operand of an operator is moved.
@fieldwise_init
struct Cell(Movable):
    var n: Int


@fieldwise_init
struct B(Movable):
    var n: Int

    def __add__(self, var o: List[Cell]) -> Cell:
        return Cell(len(o))


def main():
    var cs: List[Cell] = [Cell(1)]
    var b = B(1)
    cs[0] = b + cs^
    print(1)
