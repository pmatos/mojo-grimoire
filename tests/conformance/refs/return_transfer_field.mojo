@fieldwise_init
struct W(Movable):
    var x: List[Int]


def f(mut a: W) -> ref [a] List[Int]:
    return a.x^


def main():
    print(1)
