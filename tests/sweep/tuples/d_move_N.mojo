@fieldwise_init
struct N:
    var n: Int


def main():
    var t = (N(1), 2)
    var u = t^
    print(u[0].n)
