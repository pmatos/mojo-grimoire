@fieldwise_init
struct S:
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write(self.n)


def main():
    print(S(2))
