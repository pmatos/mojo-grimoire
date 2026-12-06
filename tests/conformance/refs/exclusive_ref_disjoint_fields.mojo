@fieldwise_init
struct Pair(Movable):
    var left: Int
    var right: Int


def add(ref a: Int, ref b: Int):
    print(a + b)


def main():
    var pair = Pair(1, 2)
    add(pair.left, pair.right)
