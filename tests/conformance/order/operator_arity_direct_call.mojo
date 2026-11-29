@fieldwise_init
struct U(Copyable):
    var m: Int

    def __radd__(self) -> Int:
        return 200


def main():
    var u = U(1)
    print(u.__radd__())
    print(zz)
