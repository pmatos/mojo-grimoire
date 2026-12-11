@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def f(var a: R) -> ref [a] R:
    return a


def main():
    print(1)
