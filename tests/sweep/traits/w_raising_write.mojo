@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]) raises:
        w.write(self.n)


def main():
    print(S(2))
