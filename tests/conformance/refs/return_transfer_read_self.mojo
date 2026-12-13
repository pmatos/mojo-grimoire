@fieldwise_init
struct T(Movable):
    var x: Int

    def me(self) -> ref [self] Self:
        return self^


def main():
    print(1)
