@fieldwise_init
struct K(Copyable):
    var v: Int


def main():
    var xs: List[List[K]] = []
    print(len(xs))
