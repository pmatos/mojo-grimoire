@fieldwise_init
struct U(Copyable):
    var m: Int

    def __bool__(deinit self, x: Int) -> Bool:
        return True


def main():
    var u = U(1)
    var w = u or u
    print(zz)
