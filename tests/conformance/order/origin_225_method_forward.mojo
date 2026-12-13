@fieldwise_init
struct P(Movable):
    var n: Int

    def get(self, mut x: Bool) -> ref [x] Bool:
        return x


def main():
    var p = P(0)
    print(p.get(missing))
