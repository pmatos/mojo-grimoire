@fieldwise_init
struct N:
    var n: Int


def main():
    var o: Optional[N] = N(1)
    print("e", o.value().n)
