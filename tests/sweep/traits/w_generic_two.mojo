@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write("S(", self.n, ")")


def show[T: Writable](x: T, y: T):
    print(x, y)


def main():
    show(S(1), S(2))
