@fieldwise_init
struct Pair(Movable):
    var x: Int
    var y: Int


def main():
    for _ in range(2):
        var p: Pair
        p = Pair(1, 2)
        print(p.x, p.y)
