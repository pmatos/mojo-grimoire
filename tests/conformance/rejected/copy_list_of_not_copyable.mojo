@fieldwise_init
struct Box(Movable):
    var v: Int


def main():
    var xs: List[Box] = []
    var ys = xs.copy()
    print(len(ys))
