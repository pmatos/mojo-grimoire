@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, w: Some[Writer]):
        w.write(self.n)


def main():
    print(S(2))
