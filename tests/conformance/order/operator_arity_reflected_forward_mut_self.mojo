@fieldwise_init
struct U(Copyable):
    var m: Int

    def __add__(mut self, o: Int) -> Int:
        return 1

    def __radd__(self) -> Int:
        return 2


def main():
    print(U(1) + U(2))
    print(zz)
