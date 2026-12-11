@fieldwise_init
struct Holder(Movable):
    var xs: List[Int]

    def set(mut self):
        ref r = self^.xs[0]
        r = 7


def main():
    var h = Holder([1, 2])
    h.set()
    print(h.xs[0])
