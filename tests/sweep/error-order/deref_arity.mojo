@fieldwise_init
struct P(Copyable):
    var a: Int

    def same(self) -> P:
        return self.copy()


def mk(k: Int) -> P:
    return P(k)


def main():
    var p = P(1)
    print(mk(1, 2).a)
