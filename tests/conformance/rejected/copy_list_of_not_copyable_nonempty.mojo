@fieldwise_init
struct Box(Movable):
    var v: Int


def main():
    var xs: List[Box] = [Box(1), Box(2)]
    var ys = xs.copy()
    print(len(ys))
