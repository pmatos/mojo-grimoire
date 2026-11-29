@fieldwise_init
struct U(Copyable):
    var m: Int

    def __bool__(var self, x: Int) -> Bool:
        return True


def main():
    var u = U(1)
    var w = u and u
    print(zz)
