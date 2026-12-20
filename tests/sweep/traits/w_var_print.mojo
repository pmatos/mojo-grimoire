@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write("S(", self.n, ")")


def main():
    var s = S(5)
    print(s)
    print(s.n)
