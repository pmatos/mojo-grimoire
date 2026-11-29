struct M(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v


def main():
    var xs: List[Int] = [1]
    var m = M(1)
    print(len(xs + [m]))
