@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, y: Int) -> Bool:
        return True

    def m(self, var y: Int) -> Bool:
        return False


def main():
    var s = S(1)
    var a = 1
    ref r = not S.m(s, a + 1)
