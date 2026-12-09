@fieldwise_init
struct Box(Movable):
    var v: Int


def main():
    var xs = [[Box(1)]]
    var ys = xs[5].copy()
    print(len(ys))
