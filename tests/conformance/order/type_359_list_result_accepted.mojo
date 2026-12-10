struct P(Copyable, Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

def g(xs: List[P]) -> List[P]:
    return xs.copy()

def main():
    var xs = List[P]()
    xs.append(P(7))
    var ys = g(xs)
    print(ys[0].v)
