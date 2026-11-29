@fieldwise_init
struct U(Copyable):
    var m: Int

    def __lt__(self) -> Bool:
        return True


def main():
    var u = U(1)
    print(u.__lt__(zz))
