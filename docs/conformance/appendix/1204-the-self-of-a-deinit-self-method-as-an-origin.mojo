@fieldwise_init
struct T:
    var x: Int

    def me(deinit self) -> ref [self] Self:
        return self


def main():
    var t = T(1)
    print(t.x)
