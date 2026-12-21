@fieldwise_init
struct N:
    var n: Int


def main():
    var t = (N(1), 2)
    print(t[0].n)
