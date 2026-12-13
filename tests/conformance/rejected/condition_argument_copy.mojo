@fieldwise_init
struct S(Movable):
    var x: Int


def id(var a: S) -> S:
    return a^


def main():
    var s = S(1)
    if id(s):
        print(1)
