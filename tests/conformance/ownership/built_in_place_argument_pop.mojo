# #1272: the same when the result is popped from the argument.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return cs.pop()


def main():
    var cs: List[Cell] = [Cell(1)]
    cs[0] = take(cs^)
    print(1)
