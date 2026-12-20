@fieldwise_init
struct S(Writable):
    var n: Int

    def write_to[W: Writer](self, mut w: W):
        w.write(self.n)


def main():
    print(S(2))
