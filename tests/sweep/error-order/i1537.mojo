@fieldwise_init
struct U(Copyable):
    var m: Int

    def __getitem__(self, a: Int, b: Int) -> Int:
        return 200


def main():
    var v = U(1)
    print(v[True])
