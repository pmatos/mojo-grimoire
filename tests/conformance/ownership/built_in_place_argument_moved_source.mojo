# #1272: the conflict precedes the use of a moved source.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def eat(var cs: List[Cell]):
    pass


def main():
    var cs: List[Cell] = [Cell(1)]
    eat(cs^)
    cs[0] = take(cs^)
    print(1)
