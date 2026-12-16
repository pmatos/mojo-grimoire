@fieldwise_init
struct P(Copyable, Movable):
    var x: Int



def main():
    var xs: List[P] = [P(1), P(2), P(1)]
    print(xs.index(P(2)))
