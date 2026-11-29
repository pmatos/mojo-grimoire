@fieldwise_init
struct U(Copyable):
    var m: Int

    def __bool__(self, x: Int) -> Bool:
        return True


def main():
    var u = U(1)
    var w = u.copy() or u.copy()
    print(zz)
