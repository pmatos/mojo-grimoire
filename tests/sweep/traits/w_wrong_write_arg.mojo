@fieldwise_init
struct P:
    var n: Int


@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write(P(self.n))


def main():
    print(S(2))
