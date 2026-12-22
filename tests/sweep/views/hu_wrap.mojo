struct W[o: MutOrigin](Movable):
    var s: Span[Int, Self.o]

    def __init__(out self, s: Span[Int, Self.o]):
        self.s = s

def f(mut l: List[Int], w: W):
    l.append(1)
    print(w.s)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs, W(xs[0:]))
