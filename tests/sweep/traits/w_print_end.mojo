@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write("S(", self.n, ")")


def main():
    print(S(1), end="")
    print(S(2))
