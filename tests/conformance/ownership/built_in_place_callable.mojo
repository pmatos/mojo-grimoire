# #1272: a call of a value moves the source.
@fieldwise_init
struct Cell(Movable):
    var n: Int


@fieldwise_init
struct F(Movable):
    var n: Int

    def __call__(self, var cs: List[Cell]) -> Cell:
        return Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    var g = F(1)
    cs[0] = g(cs^)
    print(1)
