# #1272: the method's argument holds the destination.
@fieldwise_init
struct Cell(Movable):
    var n: Int


@fieldwise_init
struct S(Movable):
    var n: Int

    def mix(var self, var cs: List[Cell]) -> Cell:
        return Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    var h = S(1)
    cs[0] = h^.mix(cs^)
    print(1)
