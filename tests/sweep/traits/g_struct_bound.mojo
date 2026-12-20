@fieldwise_init
struct Q:
    var n: Int


def g[T: Q](x: T) -> Int:
    return 1


def main():
    print(1)
