# #1272: an immutable destination precedes the conflict.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def f(cs: List[Cell]):
    cs[0] = take(cs^)


def main():
    var cs: List[Cell] = [Cell(1)]
    f(cs)
    print(1)
