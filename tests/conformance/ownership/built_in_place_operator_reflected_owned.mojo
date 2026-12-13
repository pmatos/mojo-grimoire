# #1272: a reflected operator takes its left operand by value.
@fieldwise_init
struct Cell(Movable):
    var n: Int


@fieldwise_init
struct B(Movable):
    var n: Int

    def __radd__(self, var o: List[Cell]) -> Cell:
        return Cell(len(o))


def main():
    var cs: List[Cell] = [Cell(1)]
    var b = B(1)
    cs[0] = (cs^) + b
    print(1)
