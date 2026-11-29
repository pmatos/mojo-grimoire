@fieldwise_init
struct U(Copyable):
    var m: Int

    def __radd__(self) -> Int:
        return 200


@fieldwise_init
struct W(Copyable):
    var k: Int

    def get(self, u: U) -> Int:
        return 1 + u


def main():
    print(zz)
