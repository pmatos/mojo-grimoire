@fieldwise_init
struct P(Copyable):
    var a: Int

    def same(self) -> P:
        return self.copy()


def mk(k: Int) -> P:
    return P(k)


def main():
    var p = P(1)
    ref r = mk(True)
    print(r.a)
