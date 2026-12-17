@fieldwise_init
struct K(Copyable):
    var v: Int


def main():
    var xs: List[K] = []
    print(len(xs))
