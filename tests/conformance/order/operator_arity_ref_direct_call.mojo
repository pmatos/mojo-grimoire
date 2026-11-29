@fieldwise_init
struct U(Copyable):
    var m: Int

    def __radd__(self) -> Int:
        return 1


def main():
    var u = U(1)
    ref r = u.__radd__()
    print(zz)
