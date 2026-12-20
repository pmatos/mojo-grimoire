@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write(self.n)
        w.write("|")
        w.write(self.n + 1)


def main():
    print(S(2))
