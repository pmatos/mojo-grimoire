@fieldwise_init
struct S:
    var x: Int
    var y: Int


def main():
    var s = S(1, 2, z=2)
