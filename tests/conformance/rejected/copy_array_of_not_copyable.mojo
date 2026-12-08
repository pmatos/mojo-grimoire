@fieldwise_init
struct Box(Movable):
    var v: Int


def main():
    var xs = [Box(1), Box(2)]
    var ys = xs.copy()
    print(len(ys))
