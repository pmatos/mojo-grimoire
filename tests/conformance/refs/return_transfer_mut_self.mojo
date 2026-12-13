@fieldwise_init
struct T(Movable):
    var x: Int

    def me(mut self) -> ref [self] Self:
        return self^


def main():
    var s = T(1)
    ref r = s.me()
    r.x = 2
    print(s.x)
