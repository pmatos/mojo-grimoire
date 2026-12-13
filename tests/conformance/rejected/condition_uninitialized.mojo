@fieldwise_init
struct S(Movable):
    var x: Int


def main():
    var s: S
    if s:
        print(1)
