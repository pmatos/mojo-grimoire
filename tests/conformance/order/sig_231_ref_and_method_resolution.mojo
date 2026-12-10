@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, a: Nope) -> Bool:
        return True


def main():
    var s = S(1)
    ref r = s.m(1) and True
