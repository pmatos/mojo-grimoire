@fieldwise_init
struct Box(Movable):
    var v: Int


def main():
    var k: Int
    var xs: List[List[Box]] = []
    var ys = xs[k].copy()
    print(len(ys))
