@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        w.write(self.n)


def main():
    var t = String()
    S(2).write_to(t)
    print(t)
