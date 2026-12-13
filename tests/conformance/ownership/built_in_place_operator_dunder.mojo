# #1272: the operator method called by name.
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
    cs[0] = b.__add__(cs^)
    print(1)
