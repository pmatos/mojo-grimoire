# #1272: the type of the result precedes the conflict.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> Int:
    return len(cs)


def main():
    var cs: List[Cell] = [Cell(1)]
    cs[0] = take(cs^)
    print(1)
