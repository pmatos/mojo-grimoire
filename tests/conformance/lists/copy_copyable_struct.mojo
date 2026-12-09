@fieldwise_init
struct C(Copyable):
    var v: Int


def main():
    var xs: List[C] = []
    xs.append(C(1))
    var ys = xs.copy()
    print(len(ys))
