trait K:
    def bump(mut self, by: Int):
        ...


@fieldwise_init
struct S(K):
    var n: Int

    def bump(mut self, by: Int):
        self.n += by


def g[T: K](mut x: T):
    x.bump(2)
    x.bump(3)


def main():
    var s = S(1)
    g(s)
    print(s.n)
