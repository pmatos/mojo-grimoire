def show[T: Writable](x: T):
    print(x)


@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write("S(", self.n, ")")


def main():
    show(S(4))
