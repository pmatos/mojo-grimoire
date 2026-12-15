@fieldwise_init
struct W(Copyable, Movable):
    var n: Int
    def __init__(out self, ref xs: List[W]):
        self.n = xs[1].n

def main():
    var ws: List[W] = [W(1), W(2)]
    var w = W(ws)
    print(w.n)
