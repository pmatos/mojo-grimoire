@fieldwise_init
struct U(Copyable):
    var m: Int

    def __add__(self, o: Int) -> Int:
        return 1

    def __radd__(self) -> Int:
        return 200


def main():
    var u = U(1)
    print(u + u)
    print(zz)
