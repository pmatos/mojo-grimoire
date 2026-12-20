def show[T: Writable](x: T):
    print(x)


@fieldwise_init
struct S:
    var n: Int


def main():
    show[S](S(1))
