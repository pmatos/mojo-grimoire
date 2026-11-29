@fieldwise_init
struct U(Copyable):
    var m: Int

    def __eq__(self) -> Bool:
        return True


def main():
    var u = U(1)
    print(1 == u)
    print(zz)
