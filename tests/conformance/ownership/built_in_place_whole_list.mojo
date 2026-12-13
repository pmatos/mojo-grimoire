# #1272: the whole list may be rebuilt from itself.
@fieldwise_init
struct Cell(Movable):
    var n: Int


def take(var cs: List[Cell]) -> List[Cell]:
    return [Cell(len(cs))]


def main():
    var cs: List[Cell] = [Cell(1)]
    cs = take(cs^)
    print(len(cs))
