@fieldwise_init
struct N:
    var n: Int


def main():
    var t: Tuple[N, Int] = (N(1), 2)
    print(t[0].n)
