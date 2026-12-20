trait K:
    def bump(mut self):
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def bump(mut self):
        self.n += 1


def g[T: K](mut x: T):
    x.bump()


def main():
    var s = S(5)
    g(s)
    g(s)
    print(s.n)
