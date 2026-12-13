@fieldwise_init
struct T(Copyable):
    var n: Int

    def __iadd__(mut self, k: Int) -> None:
        self.n += k


def main():
    var t = T(1)
    t += 2
    print(t.n)
