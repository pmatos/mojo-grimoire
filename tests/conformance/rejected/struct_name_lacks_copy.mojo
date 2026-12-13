@fieldwise_init
struct N(Movable):
    var x: Int


def main():
    var a = N.copy()
