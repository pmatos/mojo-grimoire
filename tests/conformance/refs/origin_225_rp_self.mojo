@fieldwise_init
struct P(Copyable, RegisterPassable):
    var n: Int

    def f(self) -> ref [self] P:
        return self


def main():
    print(1)
