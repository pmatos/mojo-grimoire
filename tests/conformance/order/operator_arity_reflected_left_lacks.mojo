@fieldwise_init
struct V(Copyable):
    var k: Int


@fieldwise_init
struct U(Copyable):
    var m: Int

    def __rsub__(self) -> Int:
        return 200


def main():
    var v = V(1)
    var u = U(1)
    print(v - u)
    print(zz)
