# #1272: a method takes the source by value.
@fieldwise_init
struct Cell(Movable):
    var n: Int


@fieldwise_init
struct S(Movable):
    var n: Int

    def take(self, var cs: List[Cell]) -> Cell:
        return Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    var s = S(1)
    cs[0] = s.take(cs^)
    print(1)
