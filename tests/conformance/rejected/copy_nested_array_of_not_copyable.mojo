@fieldwise_init
struct Box(Movable):
    var v: Int


def main():
    var xs = [[Box(1)]]
    var ys = xs.copy()
    print(len(ys))
