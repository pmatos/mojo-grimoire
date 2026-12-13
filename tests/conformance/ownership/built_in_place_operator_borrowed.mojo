# #1272: a borrowing operator moves nothing.
@fieldwise_init
struct Cell(Movable):
    var n: Int


@fieldwise_init
struct B(Movable):
    var n: Int

    def __sub__(self, o: List[Cell]) -> Cell:
        return Cell(len(o) + 1)


def main():
    var cs: List[Cell] = [Cell(1)]
    var b = B(1)
    cs[0] = b - cs^
    print(cs[0].n)
