@fieldwise_init
struct P(Copyable, Movable):
    var x: Int

    def k(self):
        _ = Self.zz


def main():
    pass
