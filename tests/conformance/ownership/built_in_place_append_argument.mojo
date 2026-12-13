# #1272: a list method's argument is not built in an element.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    cs.append(take(cs^))
    print(1)
