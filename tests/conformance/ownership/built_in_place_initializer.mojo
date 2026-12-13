# #1272: a written initializer builds its result in the destination.
struct W(Movable):
    var n: Int

    def __init__(out self, var cs: List[W]):
        self.n = len(cs)


def main():
    var cs: List[W] = [W(List[W]())]
    cs[0] = W(cs^)
    print(1)
