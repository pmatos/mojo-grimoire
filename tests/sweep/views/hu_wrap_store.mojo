struct W[o: MutOrigin](Movable):
    var s: Span[Int, Self.o]

    def __init__(out self, s: Span[Int, Self.o]):
        self.s = s

def main():
    var xs: List[Int] = [1, 2, 3]
    var w = W(xs[0:])
    w.s[0] = 7
    print(w.s)
    print(xs)
