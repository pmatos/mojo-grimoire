@fieldwise_init
struct S(Movable):
    var x: Int


def main():
    if S(nope):
        print(1)
