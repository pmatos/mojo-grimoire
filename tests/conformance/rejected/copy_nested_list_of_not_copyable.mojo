@fieldwise_init
struct Box(Movable):
    var v: Int


def main():
    var xs: List[List[Box]] = []
    var ys = xs.copy()
    print(len(ys))
