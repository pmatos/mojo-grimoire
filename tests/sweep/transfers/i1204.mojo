@fieldwise_init
struct T:
    var x: Int

    def me(deinit self) -> ref [self] Self:
        return self


def main():
    print(1)
