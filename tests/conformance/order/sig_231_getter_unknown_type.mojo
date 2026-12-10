@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def __getitem__(self, i: Nope) -> Int:
        return 1


def main():
    var s = S(1)
    var t: Int = 1
    print(s[t])
