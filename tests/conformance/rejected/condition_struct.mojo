@fieldwise_init
struct S(Movable):
    var x: Int


def main():
    var s = S(1)
    if s:
        print(1)
