@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def m(self) -> Int:
        return self.x


def main():
    P.m = 1
