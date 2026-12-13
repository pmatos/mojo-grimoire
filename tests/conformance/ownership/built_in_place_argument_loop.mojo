# #1272: the conflict is found in a loop that never runs.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Cell:
    return Cell(len(cs))


def main():
    var cs: List[Cell] = [Cell(1)]
    var k: Int = 0
    while k < 0:
        cs[0] = take(cs^)
    print(1)
