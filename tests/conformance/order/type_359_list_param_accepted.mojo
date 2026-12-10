struct P(Copyable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

def g(xs: List[P]) -> Int:
    return len(xs)

def main():
    var xs = List[P]()
    xs.append(P(3))
    print(g(xs))
