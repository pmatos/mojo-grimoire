@fieldwise_init
struct S(Movable):
    var v: Int

    def _(self) -> Int:
        return self.v


def main():
    var s = S(1)
    print(s._())
