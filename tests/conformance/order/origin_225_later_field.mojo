def f(r: R, x: Int) -> ref [x] Int:
    return x


@fieldwise_init
struct R(Movable):
    var y: Nope


def main():
    print(1)
