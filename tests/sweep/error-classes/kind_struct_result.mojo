@fieldwise_init
struct K(Copyable):
    var v: Int


def g() -> K:
    return K(1)


def main():
    print(1)
