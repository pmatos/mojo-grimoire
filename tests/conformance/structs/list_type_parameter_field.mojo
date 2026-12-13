@fieldwise_init
struct P(Copyable):
    var x: Int


def f(List: P) -> Int:
    return List.x


def main():
    print(f(P(3)))
