def show[T: Writable](x: T):
    print(x)


@fieldwise_init
struct S(Writable):
    var n: Int


def main():
    show(S(4))
