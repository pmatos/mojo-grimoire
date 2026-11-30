@fieldwise_init
struct S(Movable):
    var n: Int

    def __ne__(self, var other: S) -> Bool:
        return self.n != other.n


def main():
    var p = S(1)
    print(S(0) != p^)
    print(p.n)
