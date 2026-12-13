# #1272: an array element is not invalidated by moving the struct.
@fieldwise_init
struct Cell(Movable):
    var n: Int


struct W(Movable):
    var a: Array[Cell, 1]

    def __init__(out self):
        self.a = [Cell(1)]


def mk(var w: W) -> Cell:
    return Cell(1)


def main():
    var w = W()
    w.a[0] = mk(w^)
    print(1)
