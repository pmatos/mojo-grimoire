@fieldwise_init
struct I(ImplicitlyCopyable):
    var v: Int


def main():
    var xs: List[I] = []
    xs.append(I(1))
    var ys = xs.copy()
    print(len(ys))
