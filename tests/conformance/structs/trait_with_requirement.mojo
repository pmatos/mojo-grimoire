@fieldwise_init
struct S(Absable, Movable):
    var x: Int

    def __abs__(self) -> Self:
        return Self(self.x)


def main():
    var s = S(1)
    print(s.x)
