trait K:
    def bump(mut self):
        ...

    def bump2(mut self):
        self.bump()
        self.bump()


@fieldwise_init
struct S(K):
    var n: Int

    def bump(mut self):
        self.n += 1


def main():
    var s = S(1)
    s.bump2()
    print(s.n)
