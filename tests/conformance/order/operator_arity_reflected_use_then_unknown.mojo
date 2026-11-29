@fieldwise_init
struct U(Copyable):
    var m: Int

    def __rmul__(self, a: Int, b: Int) -> Int:
        return 200


def main():
    var u = U(1)
    print(2 * u)
    print(zz)
