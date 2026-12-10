@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __getitem__(self, i: Int) -> ref [i] Int:
        return i


def main():
    var s = S(1)
    print(s[zz])
