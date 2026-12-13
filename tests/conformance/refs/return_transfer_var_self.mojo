@fieldwise_init
struct T(Movable):
    var x: Int

    def me(var self) -> ref [self] Self:
        return self^


def main():
    var s = T(1)
    ref r = s^.me()
    s = T(2)
    print(r.x)
