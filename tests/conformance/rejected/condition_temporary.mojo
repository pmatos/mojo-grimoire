@fieldwise_init
struct S(Movable):
    var x: Int


def main():
    if S(1):
        print(1)
