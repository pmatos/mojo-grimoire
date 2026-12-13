@fieldwise_init
struct W(Movable):
    var x: List[Int]


def take(var x: List[Int]):
    print(len(x))


def f(var a: W) -> ref [a] W:
    take(a.x^)
    return a^


def main():
    print(1)
