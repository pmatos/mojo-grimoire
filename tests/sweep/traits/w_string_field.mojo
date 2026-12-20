@fieldwise_init
struct S(Writable):
    var s: String

    def write_to(self, mut w: Some[Writer]):
        w.write("S:", self.s)


def main():
    print(S("x"))
