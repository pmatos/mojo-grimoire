@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to(self, mut w: Some[Writer]):
        print("inside")
        w.write(self.n)


def main():
    print("a", S(2), "b")
